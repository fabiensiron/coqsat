From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF CDCLTrail CDCLPropagate CDCLLearn
  CDCLBackjump CDCLAnalyze CDCLAnalyzeExamples CDCLPlan CDCLStep.
Import ListNotations.

Example step_propagates :
  advance [[Pos 0]] [] =
  Progress [[Pos 0]] (imply [] [Pos 0] (Pos 0)).
Proof. reflexivity. Qed.

Example step_learns_and_backjumps :
  advance conflict_db conflict_trail =
  Progress ([Neg 0] :: conflict_db) (imply [] [Neg 0] (Neg 0)).
Proof. reflexivity. Qed.

Example step_state_remains_valid :
  invariant conflict_db ([Neg 0] :: conflict_db)
    (imply [] [Neg 0] (Neg 0)).
Proof.
  apply advance_progress with
    (db := conflict_db) (t := conflict_trail).
  - split; [apply initial_database_sound | exact conflict_trail_valid].
  - exact step_learns_and_backjumps.
Qed.

Example step_root_conflict : advance [[]] [] = ProvedUnsat.
Proof. reflexivity. Qed.

Example step_root_conflict_sound : ~ satisfiable [[]].
Proof.
  apply advance_unsat_sound with (db := [[]]) (t := []).
  - split; [apply initial_database_sound | constructor].
  - exact step_root_conflict.
Qed.

Example step_requests_decision :
  advance [[Pos 0; Pos 1]] [] = AwaitDecision.
Proof. reflexivity. Qed.

Example step_initial_empty : advance [] [] = AwaitDecision.
Proof. reflexivity. Qed.
