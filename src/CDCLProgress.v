From Coq Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From CoqSat Require Import Literal CNF Assignment CDCLTrail CDCLPropagate
  CDCLLearn CDCLAnalyze CDCLBackjump CDCLPlan.
Import ListNotations.

Definition decisions (t : trail) : list literal := map chosen (filter is_decision t).

(* [kept] accounts for decisions already passed on the newest-first walk.
   Resolving an implication only introduces literals false on the older trail. *)
Lemma analyze_decision_cut db t :
  valid_trail db t ->
  forall c kept,
    (forall k, In k c -> In (complement k) (assigned t) \/ In (complement k) kept) ->
    forall k, In k (analyze t c) ->
      In (complement k) (decisions t) \/ In (complement k) kept.
Proof.
  intro Hvalid. induction Hvalid as
    [| t l Hvalid IH Hfresh | t reason l Hvalid IH Hfresh Hreason [_ Hforce]];
    intros c kept Hfalse k Hk; simpl in *.
  - exact (Hfalse k Hk).
  - assert (Hpass : forall j, In j c ->
        In (complement j) (assigned t) \/ In (complement j) (l :: kept)).
    { intros j Hj. specialize (Hfalse j Hj). simpl. tauto. }
    specialize (IH c (l :: kept) Hpass k Hk). simpl in IH. tauto.
  - destruct (in_dec literal_eq_dec (complement l) c) as [Hin | Habsent].
    + apply (IH (resolve (complement l) c reason) kept); [| exact Hk].
      intros j Hj. apply in_app_or in Hj as [Hleft | Hright].
      * apply in_remove in Hleft as [Hleft Hneq].
        destruct (Hfalse j Hleft) as [[Heq | Hold] | Hkept]; auto.
        exfalso. apply Hneq. now rewrite Heq, complement_involutive.
      * apply in_remove in Hright as [Hright Hneq].
        rewrite complement_involutive in Hneq. left. now apply Hforce.
    + apply (IH c kept); [| exact Hk].
      intros j Hj. destruct (Hfalse j Hj) as [[Heq | Hold] | Hkept]; auto.
      exfalso. apply Habsent. now rewrite Heq, complement_involutive.
Qed.

Lemma decisions_assigned t : incl (decisions t) (assigned t).
Proof.
  intros l Hin. apply in_map_iff in Hin as [e [<- He]].
  apply filter_In in He as [He _]. now apply in_map.
Qed.

Lemma fresh_unassigned t l :
  fresh (variable l) (assigned t) ->
  is_true t l = false /\ is_false t l = false.
Proof.
  intro Hfresh. split.
  - destruct (is_true t l) eqn:H; [| reflexivity].
    apply is_true_spec in H. exfalso. exact (Hfresh l H eq_refl).
  - destruct (is_false t l) eqn:H; [| reflexivity].
    apply is_false_spec in H. exfalso. apply (Hfresh _ H).
    apply variable_complement.
Qed.

Lemma forced_unit t c l :
  consistent (assigned t) ->
  NoDup c ->
  fresh (variable l) (assigned t) ->
  forces t c l ->
  inspect t c = Unit l.
Proof.
  intros Hconsistent Hnodup Hfresh [Hin Hforce].
  destruct (fresh_unassigned t l Hfresh) as [Hnottrue Hnotfalse].
  unfold inspect.
  assert (Hsat : existsb (is_true t) c = false).
  { destruct (existsb (is_true t) c) eqn:H; [| reflexivity].
    apply existsb_exists in H as [k [Hk Htrue]].
    destruct (literal_eq_dec k l) as [-> | Hneq]; [congruence |].
    apply is_true_spec in Htrue. exfalso.
    exact (Hconsistent k Htrue (Hforce k Hk Hneq)). }
  rewrite Hsat.
  assert (Hmember : forall k, In k (remaining t c) <-> k = l).
  { intro k. unfold remaining. rewrite filter_In. split.
    - intros [Hk Hkeep].
      destruct (literal_eq_dec k l) as [-> | Hneq]; [reflexivity |].
      pose proof (proj2 (is_false_spec t k) (Hforce k Hk Hneq)) as Hfalse.
      now rewrite Hfalse in Hkeep.
    - intros ->. split; [exact Hin | now rewrite Hnotfalse]. }
  assert (Hunique : NoDup (remaining t c)).
  { unfold remaining. now apply NoDup_filter. }
  destruct (remaining t c) as [| k [| j rest]].
  - specialize (proj2 (Hmember l) eq_refl) as H. contradiction.
  - rewrite (proj1 (Hmember k) (or_introl eq_refl)). reflexivity.
  - assert (Hk : k = l) by (apply Hmember; now left).
    assert (Hj : j = l) by (apply Hmember; now right; left).
    subst k j. inversion Hunique as [| x xs Hnotin Htail].
    exfalso. apply Hnotin. now left.
Qed.

Lemma backjump_drop_decide t l target :
  target <= level t -> backjump target (decide t l) = backjump target t.
Proof.
  intro Hle. change ((if S (level t) <=? target then decide t l
                      else backjump target t) = backjump target t).
  assert (Htest : (S (level t) <=? target) = false) by (apply Nat.leb_gt; lia).
  now rewrite Htest.
Qed.

Lemma backjump_drop_imply t reason l target :
  target < level t -> backjump target (imply t reason l) = backjump target t.
Proof.
  intro Hlt. change ((if level t <=? target then imply t reason l
                      else backjump target t) = backjump target t).
  now rewrite (proj2 (Nat.leb_gt _ _) Hlt).
Qed.

(* The newest involved decision has its opposite forced immediately
   before it was made. Uninvolved newer entries can all be skipped. *)
Theorem decision_cut_asserts db t :
  valid_trail db t ->
  forall c, c <> [] -> NoDup c ->
  (forall k, In k c -> In (complement k) (decisions t)) ->
  exists newer older d,
    t = newer ++ decide older d /\
    level older < level t /\
    backjump (level older) t = older /\
    inspect older c = Unit (complement d).
Proof.
  intro Hvalid. induction Hvalid as
    [| t d Hvalid IH Hfresh | t reason d Hvalid IH Hfresh Hreason Hforce];
    intros c Hnonempty Hnodup Hcut.
  - destruct c as [| k rest]; [contradiction |].
    specialize (Hcut k (or_introl eq_refl)). contradiction.
  - destruct (in_dec literal_eq_dec (complement d) c) as [Hin | Hout].
    + exists [], t, d. split; [reflexivity |].
      rewrite level_decide. split; [lia |]. split.
      * rewrite backjump_drop_decide by lia.
        exact (backjump_stable db t (level t) Hvalid (Nat.le_refl _)).
      * apply forced_unit.
        -- exact (valid_trail_consistent db t Hvalid).
        -- exact Hnodup.
        -- now rewrite variable_complement.
        -- split; [exact Hin |].
           intros k Hk Hneq. apply decisions_assigned.
           destruct (Hcut k Hk) as [Heq | Hold]; [| exact Hold].
           change (d = complement k) in Heq.
           exfalso. apply Hneq. now rewrite Heq, complement_involutive.
    + assert (Holder : forall k, In k c -> In (complement k) (decisions t)).
      { intros k Hk. destruct (Hcut k Hk) as [Heq | Hold]; [| exact Hold].
        change (d = complement k) in Heq.
        exfalso. apply Hout. now rewrite Heq, complement_involutive. }
      destruct (IH c Hnonempty Hnodup Holder)
        as [newer [older [choice [Ht [Hlt [Hjump Hunit]]]]]].
      exists ({| chosen := d; decision_level := S (level t); source := Decision |} :: newer),
        older, choice.
      split.
      * exact (f_equal (cons {| chosen := d; decision_level := S (level t);
                               source := Decision |}) Ht).
      * rewrite level_decide. split; [lia |]. split; [| exact Hunit].
        now rewrite backjump_drop_decide by lia.
  - destruct (IH c Hnonempty Hnodup Hcut)
      as [newer [older [choice [Ht [Hlt [Hjump Hunit]]]]]].
    exists ({| chosen := d; decision_level := level t; source := Implied reason |} :: newer),
      older, choice.
    split.
    + exact (f_equal (cons {| chosen := d; decision_level := level t;
                             source := Implied reason |}) Ht).
    + rewrite level_imply. split; [exact Hlt |]. split; [| exact Hunit].
      now rewrite backjump_drop_imply by exact Hlt.
Qed.

Definition clause_at_conflict t c := normalize (analyze t c).

Lemma analyzed_cut db t c :
  valid_trail db t -> falsified t c ->
  forall k, In k (clause_at_conflict t c) -> In (complement k) (decisions t).
Proof.
  intros Htrail Hfalse k Hin.
  apply (proj1 (normalize_in _ _)) in Hin.
  destruct (analyze_decision_cut db t Htrail c [] (fun j Hj => or_introl (Hfalse j Hj))
              k Hin) as [H | []]. exact H.
Qed.

Lemma find_asserting_complete t c bound target l :
  target < bound -> inspect (backjump target t) c = Unit l ->
  exists n k, find_asserting t c bound = Some (n, k).
Proof.
  intros Htarget Hunit.
  induction bound as [| bound IH]; [lia |].
  simpl. destruct (find_asserting t c bound) as [[n k] |] eqn:Hlower.
  - now exists n, k.
  - destruct (Nat.eq_dec target bound) as [-> | Hneq].
    + rewrite Hunit. now exists bound, l.
    + destruct IH as [n [k Hsome]]; [lia | discriminate].
Qed.

Theorem conflict_plan_total db t c :
  valid_trail db t -> scan t db = FoundConflict c ->
  plan t db = RootUnsat \/ exists learned target l, plan t db = Assert learned target l.
Proof.
  intros Htrail Hscan. pose proof (proj2 (scan_conflict t db c Hscan)) as Hfalse.
  unfold plan, plan_conflict. rewrite Hscan.
  fold (clause_at_conflict t c).
  destruct (clause_at_conflict t c) as [| h rest] eqn:Hlearned; [now left |].
  assert (Hnodup : NoDup (clause_at_conflict t c)) by apply normalize_nodup.
  destruct (decision_cut_asserts db t Htrail (clause_at_conflict t c))
    as [newer [older [choice [_ [Hlt [Hjump Hunit]]]]]].
  - rewrite Hlearned. discriminate.
  - exact Hnodup.
  - now apply (analyzed_cut db t c Htrail Hfalse).
  - rewrite <- Hjump in Hunit. rewrite Hlearned in Hunit.
    destruct (find_asserting_complete t (h :: rest) (level t) (level older)
                (complement choice) Hlt Hunit) as [n [l Hfind]].
    rewrite Hfind. right. eauto.
Qed.

(* For novelty we only need to remember that no clause could have
   propagated the opposite of a decision when that decision was made. *)
Fixpoint decisions_safe (db : cnf) (t : trail) : Prop :=
  match t with
  | [] => True
  | e :: older =>
      (source e = Decision ->
       forall c, In c db -> inspect older c <> Unit (complement (chosen e))) /\
      decisions_safe db older
  end.

Lemma decisions_safe_suffix db newer older :
  decisions_safe db (newer ++ older) -> decisions_safe db older.
Proof.
  induction newer as [| e rest IH]; simpl; [trivial |].
  intros [_ Hsafe]. now apply IH.
Qed.

Theorem conflict_learned_new db t c learned target l :
  valid_trail db t -> decisions_safe db t ->
  scan t db = FoundConflict c ->
  plan t db = Assert learned target l ->
  NoDup learned /\ ~ In learned db.
Proof.
  intros Htrail Hsafe Hscan Hplan.
  pose proof (proj2 (scan_conflict t db c Hscan)) as Hfalse.
  unfold plan, plan_conflict in Hplan. rewrite Hscan in Hplan.
  fold (clause_at_conflict t c) in Hplan.
  destruct (clause_at_conflict t c) as [| h rest] eqn:Hlearned in Hplan;
    [discriminate |].
  destruct (find_asserting t (h :: rest) (level t)) as [[n k] |];
    [| discriminate].
  injection Hplan as <- <- <-. rewrite <- Hlearned.
  assert (Hnodup : NoDup (clause_at_conflict t c)) by apply normalize_nodup.
  split; [exact Hnodup |].
  intro Hin.
  destruct (decision_cut_asserts db t Htrail (clause_at_conflict t c))
    as [newer [older [d [Ht [_ [_ Hunit]]]]]].
  - rewrite Hlearned. discriminate.
  - exact Hnodup.
  - now apply (analyzed_cut db t c Htrail Hfalse).
  - rewrite Ht in Hsafe. apply decisions_safe_suffix in Hsafe.
    exact (proj1 Hsafe eq_refl _ Hin Hunit).
Qed.

Lemma backjump_safe db target t :
  decisions_safe db t -> decisions_safe db (backjump target t).
Proof.
  induction t as [| e rest IH]; [trivial |].
  cbn [backjump]. intro Hsafe.
  destruct (decision_level e <=? target); [exact Hsafe |].
  now apply IH, (proj2 Hsafe).
Qed.

Lemma fresh_tail e t x :
  fresh x (assigned (e :: t)) -> fresh x (assigned t).
Proof. intros H k Hin. apply H. now right. Qed.

(* The asserting variable is absent from the whole retained trail.
   Thus the new clause could not have forced the opposite of any
   retained decision. This keeps the novelty invariant inductive. *)
Lemma asserting_clause_safe db c t l :
  In l c -> fresh (variable l) (assigned t) ->
  decisions_safe db t -> decisions_safe (c :: db) t.
Proof.
  induction t as [| e older IH]; [trivial |].
  intros Hin Hfresh [Hsafe Holder]. split.
  - intros Hdecision k [<- | Hk] Hunit.
    + destruct (inspect_unit older c _ Hunit) as [_ Hforce].
      assert (Hneq : l <> complement (chosen e)).
      { intros Heq. apply (Hfresh (chosen e)); [now left |].
        now rewrite Heq, variable_complement. }
      exact (fresh_tail e older _ Hfresh _ (Hforce l Hin Hneq)
               (variable_complement l)).
    + exact (Hsafe Hdecision k Hk Hunit).
  - apply IH; [exact Hin | now apply fresh_tail in Hfresh | exact Holder].
Qed.

Lemma plan_assert_unit db t c target l :
  plan t db = Assert c target l -> inspect (backjump target t) c = Unit l.
Proof.
  unfold plan, plan_conflict. destruct (scan t db) as [| conflict | reason k];
    try discriminate.
  destruct (normalize (analyze t conflict)) as [| h rest]; [discriminate |].
  destruct (find_asserting t (h :: rest) (level t)) as [[n k] |] eqn:Hfind;
    [| discriminate].
  intro H. injection H as <- <- <-.
  exact (proj2 (find_asserting_sound _ _ _ _ _ Hfind)).
Qed.

Lemma scan_quiet t db :
  scan t db = NoEvent ->
  forall c, In c db -> inspect t c = Satisfied \/ inspect t c = Open.
Proof.
  induction db as [| h rest IH]; [intros _ c [] |].
  cbn [scan]. destruct (inspect t h) eqn:Hhead; try discriminate;
    intros H c [<- | Hin]; auto.
Qed.

Lemma inspect_falsified t c :
  consistent (assigned t) -> falsified t c -> inspect t c = Conflict.
Proof.
  intros Hconsistent Hfalse. unfold inspect.
  assert (Hsat : existsb (is_true t) c = false).
  { destruct (existsb (is_true t) c) eqn:H; [| reflexivity].
    apply existsb_exists in H as [k [Hin Htrue]].
    apply is_true_spec in Htrue. exfalso.
    exact (Hconsistent k Htrue (Hfalse k Hin)). }
  rewrite Hsat.
  destruct (remaining t c) as [| h rest] eqn:Hremaining; [reflexivity |].
  assert (Hin : In h (remaining t c)) by (rewrite Hremaining; now left).
  unfold remaining in Hin. apply filter_In in Hin as [Hin Hkeep].
  pose proof (proj2 (is_false_spec t h) (Hfalse h Hin)) as H.
  now rewrite H in Hkeep.
Qed.
