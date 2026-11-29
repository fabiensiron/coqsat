From Coq Require Import Lists.List Bool.Bool.
From CoqSat Require Import Literal CNF Assignment CDCLTrail.
Import ListNotations.

Inductive clause_status :=
| Satisfied
| Conflict
| Unit (l : literal)
| Open.

Definition is_true (t : trail) (l : literal) : bool :=
  existsb (fun e => if literal_eq_dec (chosen e) l then true else false) t.

Definition is_false (t : trail) (l : literal) : bool :=
  is_true t (complement l).

Definition remaining (t : trail) (c : clause) : clause :=
  filter (fun l => negb (is_false t l)) c.

Definition inspect (t : trail) (c : clause) : clause_status :=
  if existsb (is_true t) c then Satisfied
  else match remaining t c with
       | [] => Conflict
       | [l] => Unit l
       | _ => Open
       end.

Lemma is_true_spec t l : is_true t l = true <-> In l (assigned t).
Proof.
  unfold is_true, assigned. rewrite existsb_exists, in_map_iff.
  split.
  - intros [e [Hin Htest]].
    destruct (literal_eq_dec (chosen e) l); [now exists e | discriminate].
  - intros [e [Heq Hin]]. exists e. split; [exact Hin |].
    destruct (literal_eq_dec (chosen e) l); [reflexivity | contradiction].
Qed.

Lemma is_false_spec t l :
  is_false t l = true <-> In (complement l) (assigned t).
Proof. apply is_true_spec. Qed.

Lemma absent_remaining t c k :
  In k c -> ~ In k (remaining t c) -> is_false t k = true.
Proof.
  intros Hin Habsent. unfold remaining in Habsent.
  destruct (is_false t k) eqn:Hfalse; [reflexivity |].
  exfalso. apply Habsent. apply filter_In. split; [exact Hin |].
  now rewrite Hfalse.
Qed.

Theorem inspect_conflict t c :
  inspect t c = Conflict -> falsified t c.
Proof.
  unfold inspect. destruct (existsb (is_true t) c); [discriminate |].
  destruct (remaining t c) as [| l [| k tail]] eqn:Hremaining;
    try discriminate.
  intros _ k Hin. apply is_false_spec.
  apply absent_remaining with (c := c); [exact Hin |].
  now rewrite Hremaining.
Qed.

Theorem inspect_unit t c l :
  inspect t c = Unit l -> forces t c l.
Proof.
  unfold inspect.
  destruct (existsb (is_true t) c) eqn:Htrue; [discriminate |].
  destruct (remaining t c) as [| k [| j tail]] eqn:Hremaining;
    try discriminate.
  intros Heq. inversion Heq; subst k. split.
  - assert (Hmember : In l (remaining t c)) by (rewrite Hremaining; now left).
    unfold remaining in Hmember. now apply filter_In in Hmember as [Hin _].
  - intros k Hin Hneq. apply is_false_spec.
    apply absent_remaining with (c := c); [exact Hin |].
    rewrite Hremaining. intros [Hsame | []]. exact (Hneq (eq_sym Hsame)).
Qed.

(* A reported unit is on a variable not already assigned in a consistent
   trail. This is the precondition needed to extend the trail. *)
Lemma inspect_unit_fresh t c l :
  inspect t c = Unit l ->
  fresh (variable l) (assigned t).
Proof.
  intro Hunit.
  pose proof (inspect_unit t c l Hunit) as [Hl _].
  unfold inspect in Hunit.
  destruct (existsb (is_true t) c) eqn:Hsat; [discriminate |].
  destruct (remaining t c) as [| j [| z rest]] eqn:Hremain;
    try discriminate.
  inversion Hunit; subst j.
  assert (Hnot_true : is_true t l = false).
  { destruct (is_true t l) eqn:Hvalue; [| reflexivity].
    assert (Hexists : existsb (is_true t) c = true).
    { apply existsb_exists. now exists l. }
    congruence. }
  assert (Hnot_false : is_false t l = false).
  { assert (Hmember : In l (remaining t c)) by (rewrite Hremain; now left).
    unfold remaining in Hmember. apply filter_In in Hmember as [_ Hkeep].
    destruct (is_false t l); [discriminate | reflexivity]. }
  intros k Hin Heq.
  destruct (same_variable_cases k l Heq) as [-> | ->].
  - apply is_true_spec in Hin. congruence.
  - apply is_false_spec in Hin. congruence.
Qed.

Inductive scan_result :=
| NoEvent
| FoundConflict (reason : clause)
| FoundUnit (reason : clause) (l : literal).

Fixpoint scan (t : trail) (db : cnf) : scan_result :=
  match db with
  | [] => NoEvent
  | c :: rest =>
      match inspect t c with
      | Conflict => FoundConflict c
      | Unit l => FoundUnit c l
      | Satisfied | Open => scan t rest
      end
  end.

Theorem scan_conflict t db c :
  scan t db = FoundConflict c -> In c db /\ falsified t c.
Proof.
  induction db as [| d rest IH]; simpl; [discriminate |].
  destruct (inspect t d) eqn:Hinspect;
    try (intro H; apply IH in H as [Hin Hfalse]; split; [now right | exact Hfalse]);
    try discriminate.
  intro H. inversion H; subst d.
  split; [now left | now apply inspect_conflict].
Qed.

Theorem scan_unit t db c l :
  scan t db = FoundUnit c l ->
  In c db /\ forces t c l /\ fresh (variable l) (assigned t).
Proof.
  induction db as [| d rest IH]; simpl; [discriminate |].
  destruct (inspect t d) eqn:Hinspect;
    try (intro H; apply IH in H as [Hin [Hforce Hfresh]];
         split; [now right | auto]);
    try discriminate.
  intro H. inversion H; subst d.
  split; [now left |].
  subst l0.
  split; [exact (inspect_unit t c l Hinspect) |
          exact (inspect_unit_fresh t c l Hinspect)].
Qed.

Corollary scan_unit_valid db t c l :
  valid_trail db t ->
  scan t db = FoundUnit c l ->
  valid_trail db (imply t c l).
Proof.
  intros Hvalid Hscan.
  apply scan_unit in Hscan as [Hin [Hforce Hfresh]].
  now apply valid_implied.
Qed.

Corollary scan_conflict_no_model db t c rho :
  scan t db = FoundConflict c ->
  extends rho (assigned t) ->
  eval_cnf rho db <> true.
Proof.
  intros Hscan Hext.
  apply scan_conflict in Hscan as [Hin Hfalse].
  exact (conflict_excludes_model db t c rho Hin Hfalse Hext).
Qed.
