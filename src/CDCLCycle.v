From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF Assignment CDCLTrail
  CDCLPropagate CDCLLearn CDCLStep CDCLDecision.
Import ListNotations.

(* A complete state transition, but not a recursive solver. Unexpected or
   unresolved cases are explicit and never converted to UNSAT. *)
Inductive move_result :=
| Moved (db : cnf) (t : trail)
| SatAnswer (model : assignment)
| UnsatAnswer
| BlockedConflict (learned : clause)
| BlockedDecision
| InternalMismatch.

Definition cycle (original db : cnf) (t : trail) : move_result :=
  match advance db t with
  | Progress db' t' => Moved db' t'
  | ProvedUnsat => UnsatAnswer
  | UnresolvedConflict c => BlockedConflict c
  | PlannerMismatch => InternalMismatch
  | AwaitDecision =>
      match select original t with
      | FoundSat model => SatAnswer model
      | Choose l => Moved db (decide t l)
      | NoCandidate => BlockedDecision
      end
  end.

Theorem cycle_moved original db t db' t' :
  invariant original db t ->
  cycle original db t = Moved db' t' ->
  invariant original db' t'.
Proof.
  intros [Hdb Htrail].
  unfold cycle.
  destruct (advance db t) as [nextdb nexttrail | | | c |] eqn:Hadvance;
    try discriminate.
  - intro H. inversion H; subst db' t'.
    exact (advance_progress original db t nextdb nexttrail
             (conj Hdb Htrail) Hadvance).
  - destruct (select original t) as [model | l |] eqn:Hselect;
      try discriminate.
    intro H. inversion H; subst db' t'.
    destruct (select_decision_sound original db t l Htrail Hselect)
      as [_ Hvalid].
    now split.
Qed.

Theorem cycle_sat_extends original db t model :
  invariant original db t ->
  cycle original db t = SatAnswer model ->
  consistent model /\
  forall rho, extends rho model -> eval_cnf rho original = true.
Proof.
  intros [_ Htrail].
  unfold cycle.
  destruct (advance db t) as [nextdb nexttrail | | | c |];
    try discriminate.
  destruct (select original t) as [found | l |] eqn:Hselect;
    try discriminate.
  intro H. inversion H; subst found.
  exact (select_sat_extends original db t model Htrail Hselect).
Qed.

Corollary cycle_sat_sound original db t model :
  invariant original db t ->
  cycle original db t = SatAnswer model ->
  consistent model /\ eval_cnf (complete model) original = true.
Proof.
  intros Hstate Hsat.
  destruct (cycle_sat_extends original db t model Hstate Hsat) as [Hcons Hmodel].
  split; [exact Hcons |]. apply Hmodel. now apply complete_extends.
Qed.

Corollary cycle_sat_satisfiable original db t model :
  invariant original db t ->
  cycle original db t = SatAnswer model ->
  satisfiable original.
Proof.
  intros Hstate Hsat.
  destruct (cycle_sat_sound original db t model Hstate Hsat)
    as [_ Hmodel].
  now exists (complete model).
Qed.

Theorem cycle_unsat_sound original db t :
  invariant original db t ->
  cycle original db t = UnsatAnswer ->
  ~ satisfiable original.
Proof.
  intro Hstate. unfold cycle.
  destruct (advance db t) as [nextdb nexttrail | | | c |] eqn:Hadvance;
    try discriminate.
  - intro H. exact (advance_unsat_sound original db t Hstate Hadvance).
  - destruct (select original t); discriminate.
Qed.

Theorem cycle_no_mismatch original db t :
  cycle original db t <> InternalMismatch.
Proof.
  unfold cycle.
  destruct (advance db t) as [nextdb nexttrail | | | c |] eqn:Hadvance;
    try discriminate.
  - destruct (select original t); discriminate.
  - exfalso. exact (advance_no_mismatch db t Hadvance).
Qed.
