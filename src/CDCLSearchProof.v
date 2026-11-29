From Coq Require Import Lists.List Lia.
From CoqSat Require Import Literal CNF Assignment Restrict CDCLTrail
  CDCLPropagate CDCLLearn CDCLBackjump CDCLPlan CDCLStep CDCLDecision
  CDCLCycle CDCLProgress CDCLBound.
Import ListNotations.

Record search_ok (original db : cnf) (t : trail) : Prop := {
  search_invariant : invariant original db t;
  search_input : incl original db;
  search_safe : decisions_safe db t;
  search_db_scope : incl (concat db) (alphabet original);
  search_trail_scope : incl (assigned t) (alphabet original)
}.

Theorem initial_search_ok f : search_ok f f [].
Proof.
  constructor.
  - split; [apply initial_database_sound | constructor].
  - apply incl_refl.
  - exact I.
  - intros k Hin. unfold alphabet. apply in_app_iff. now left.
  - intros k [].
Qed.

Lemma clause_in_scope original db c :
  incl (concat db) (alphabet original) ->
  In c db -> incl c (alphabet original).
Proof.
  intros Hscope Hc l Hl. apply Hscope. apply in_concat. now exists c.
Qed.

Lemma forallb_false_member {A} (p : A -> bool) (xs : list A) :
  forallb p xs = false -> exists x, In x xs /\ p x = false.
Proof.
  induction xs as [| c rest IH]; simpl; [discriminate |].
  destruct (p c) eqn:Hc; intros H.
  - destruct (IH H) as [d [Hin Hfalse]]. exists d. now split; [right |].
  - exists c. now split; [left |].
Qed.

Theorem cycle_not_blocked_decision original db t :
  search_ok original db t -> cycle original db t <> BlockedDecision.
Proof.
  intros [[Hdb Htrail] Hinput Hsafe Hdbscope Htscope].
  unfold cycle. destruct (advance db t) eqn:Hadvance; try discriminate.
  unfold select.
  destruct (trail_satisfies t original) eqn:Heval;
    [discriminate |].
  destruct (pick_formula t original) eqn:Hpick; [discriminate |].
  intros _. apply advance_await in Hadvance.
  pose proof (valid_trail_consistent db t Htrail) as Hcons.
  apply forallb_false_member in Heval as [c [Hc Hclause]].
  assert (Hfalsified : falsified t c).
  { intros k Hk.
    destruct (free_variable_false t k (pick_formula_none t original Hpick c k Hc Hk))
      as [Htrue | Hopp]; [| exact Hopp].
    assert (Hsat : existsb (is_true t) c = true).
    { apply existsb_exists. exists k. split; [exact Hk | now apply is_true_spec]. }
    congruence. }
  destruct (scan_quiet t db Hadvance c (Hinput c Hc)) as [Hstatus | Hstatus];
    rewrite (inspect_falsified t c Hcons Hfalsified) in Hstatus; discriminate.
Qed.

Theorem cycle_not_blocked_conflict original db t c :
  search_ok original db t -> cycle original db t <> BlockedConflict c.
Proof.
  intros [[_ Htrail] _ _ _ _].
  unfold cycle, advance.
  destruct (scan t db) as [| conflict | reason k] eqn:Hscan; try discriminate.
  - destruct (select original t); discriminate.
  - rewrite <- (plan_on_conflict t db conflict Hscan).
    destruct (conflict_plan_total db t conflict Htrail Hscan)
      as [Hroot | [learned [target [l Hassert]]]];
      [rewrite Hroot | rewrite Hassert]; discriminate.
Qed.

Lemma decision_scope original l :
  occurs (variable l) original -> In l (alphabet original).
Proof.
  intros [c [k [Hc [Hk Hvar]]]].
  destruct (same_variable_cases k l Hvar) as [-> | Hopp].
  - exact (input_in_alphabet original c l Hc Hk).
  - pose proof (input_in_alphabet original c k Hc Hk) as Hin.
    apply alphabet_complement in Hin. now rewrite Hopp, complement_involutive in Hin.
Qed.

Lemma extend_scope original t l :
  incl (assigned t) (alphabet original) ->
  In l (alphabet original) -> incl (l :: assigned t) (alphabet original).
Proof. intros Hscope Hl k [<- | Hk]; [exact Hl | now apply Hscope]. Qed.

Theorem cycle_decreases original db t db' t' :
  search_ok original db t ->
  cycle original db t = Moved db' t' ->
  search_ok original db' t' /\
  search_measure original db' t' < search_measure original db t.
Proof.
  intros [Hinv Hinput Hsafe Hdbscope Htscope] Hmove.
  pose proof (cycle_moved original db t db' t' Hinv Hmove) as Hinv'.
  destruct Hinv as [Hdb Htrail].
  unfold cycle, advance in Hmove.
  destruct (scan t db) as [| conflict | reason l] eqn:Hscan.
  - destruct (select original t) as [model | l |] eqn:Hselect; try discriminate.
    injection Hmove as <- <-.
    destruct (select_decision_sound original db t l Htrail Hselect) as [Hocc Hvalid].
    assert (Hscope' : incl (assigned (decide t l)) (alphabet original)).
    { rewrite assigned_decide. apply extend_scope; [exact Htscope |].
      now apply decision_scope. }
    split.
    + constructor; try assumption.
      split; [| exact Hsafe]. intros _ c Hc Hunit.
      destruct (scan_quiet t db Hscan c Hc) as [Hstatus | Hstatus];
        congruence.
    + apply measure_extend.
      pose proof (trail_length_bound db (decide t l) _ Hvalid Hscope') as Hlen.
      change (S (length t) <= length (alphabet original)) in Hlen. lia.
  - rewrite <- (plan_on_conflict t db conflict Hscan) in Hmove.
    destruct (plan t db) as [| | c target l | c] eqn:Hplan; try discriminate.
    injection Hmove as <- <-.
    destruct (conflict_learned_new db t conflict c target l Htrail Hsafe Hscan Hplan)
      as [Hnodup Hnew].
    destruct (plan_assert_sound original db t c target l Hdb Htrail Hplan)
      as [_ [_ [_ [Hfalse _]]]].
    pose proof (plan_assert_unit db t c target l Hplan) as Hunit.
    pose proof (proj1 (inspect_unit _ _ _ Hunit)) as Hin.
    assert (Hcscope : incl c (alphabet original)).
    { intros k Hk. specialize (Htscope _ (Hfalse k Hk)).
      apply alphabet_complement in Htscope.
      now rewrite complement_involutive in Htscope. }
    split; [constructor | now apply measure_learn].
    + exact Hinv'.
    + intros k Hk. right. now apply Hinput.
    + split; [discriminate |].
      apply asserting_clause_safe with (l := l).
      * exact Hin.
      * now apply inspect_unit_fresh with (c := c).
      * now apply backjump_safe.
    + intros k Hk. apply in_app_iff in Hk as [Hk | Hk].
      * now apply Hcscope.
      * now apply Hdbscope.
    + rewrite assigned_imply. apply extend_scope.
      * intros k Hk. apply Htscope. now apply backjump_assigned_incl in Hk.
      * now apply Hcscope.
  - injection Hmove as <- <-.
    destruct (scan_unit t db reason l Hscan) as [Hreason [[Hin _] Hfresh]].
    assert (Hscope' : incl (assigned (imply t reason l)) (alphabet original)).
    { rewrite assigned_imply. apply extend_scope; [exact Htscope |].
      exact (clause_in_scope original db reason Hdbscope Hreason l Hin). }
    split.
    + constructor; try assumption. split; [discriminate | exact Hsafe].
    + apply measure_extend.
      pose proof (trail_length_bound db (imply t reason l) _
        (proj2 Hinv') Hscope') as Hlen.
      change (S (length t) <= length (alphabet original)) in Hlen. lia.
Qed.
