From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF Assignment CDCLTrail
  CDCLPropagate CDCLLearn CDCLBackjump CDCLAnalyze CDCLPlan.
Import ListNotations.

(* One transition only. In particular, AwaitDecision does not claim SAT,
   and UnresolvedConflict does not claim UNSAT. *)
Inductive step_result :=
| Progress (db : cnf) (t : trail)
| ProvedUnsat
| AwaitDecision
| UnresolvedConflict (learned : clause)
| PlannerMismatch.

Definition advance (db : cnf) (t : trail) : step_result :=
  match scan t db with
  | NoEvent => AwaitDecision
  | FoundUnit c l => Progress db (imply t c l)
  | FoundConflict conflict =>
      match plan_conflict t conflict with
      | RootUnsat => ProvedUnsat
      | Assert c target l =>
          Progress (c :: db) (imply (backjump target t) c l)
      | Unresolved c => UnresolvedConflict c
      | NoConflict => PlannerMismatch
      end
  end.

Definition invariant (original db : cnf) (t : trail) : Prop :=
  sound_database original db /\ valid_trail db t.

Theorem advance_progress original db t db' t' :
  invariant original db t ->
  advance db t = Progress db' t' ->
  invariant original db' t'.
Proof.
  intros [Hdb Htrail].
  unfold advance.
  destruct (scan t db) as [| conflict | reason l] eqn:Hscan;
    try discriminate.
  - rewrite <- (plan_on_conflict t db conflict Hscan).
    destruct (plan t db) as [| | c target lit | c] eqn:Hplan;
      try discriminate.
    intro Hresult. inversion Hresult; subst db' t'.
    pose proof (plan_assert_sound original db t c target lit
      Hdb Htrail Hplan) as [_ [Hdb' [Htrail' _]]].
    now split.
  - intro Hresult. inversion Hresult; subst db' t'.
    split; [exact Hdb | now apply scan_unit_valid with (c := reason)].
Qed.

Theorem advance_unsat_sound original db t :
  invariant original db t ->
  advance db t = ProvedUnsat ->
  ~ satisfiable original.
Proof.
  intros [Hdb Htrail].
  unfold advance.
  destruct (scan t db) as [| conflict | reason l] eqn:Hscan;
    try discriminate.
  rewrite <- (plan_on_conflict t db conflict Hscan).
  destruct (plan t db) as [| | c target lit | c] eqn:Hplan;
    try discriminate.
  intros _. exact (plan_root_unsat original db t Hdb Htrail Hplan).
Qed.

Theorem advance_await db t :
  advance db t = AwaitDecision -> scan t db = NoEvent.
Proof.
  unfold advance.
  destruct (scan t db) as [| c | c l] eqn:Hscan;
    try discriminate.
  - intros _. reflexivity.
  - destruct (plan_conflict t c); discriminate.
Qed.

Lemma conflict_has_plan db t c :
  scan t db = FoundConflict c -> plan t db <> NoConflict.
Proof.
  intro Hscan. unfold plan, plan_conflict.
  rewrite Hscan. destruct (normalize (analyze t c)) as [| l rest];
    [discriminate |].
  destruct (find_asserting t (l :: rest) (level t)) as [[target k] |];
    discriminate.
Qed.

Theorem advance_no_mismatch db t :
  advance db t <> PlannerMismatch.
Proof.
  unfold advance.
  destruct (scan t db) as [| c | c l] eqn:Hscan;
    try discriminate.
  rewrite <- (plan_on_conflict t db c Hscan).
  destruct (plan t db) eqn:Hplan; try discriminate.
  exfalso. exact (conflict_has_plan db t c Hscan Hplan).
Qed.

Theorem advance_unresolved_sound original db t c :
  invariant original db t ->
  advance db t = UnresolvedConflict c ->
  entailed original c /\ falsified t c.
Proof.
  intros [Hdb Htrail].
  unfold advance.
  destruct (scan t db) as [| conflict | reason l] eqn:Hscan;
    try discriminate.
  rewrite <- (plan_on_conflict t db conflict Hscan).
  destruct (plan t db) as [| | learned target lit | learned] eqn:Hplan;
    try discriminate.
  intro Hresult. inversion Hresult; subst learned.
  exact (plan_unresolved_sound original db t c Hdb Htrail Hplan).
Qed.
