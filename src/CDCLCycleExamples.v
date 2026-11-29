From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF Assignment CDCLTrail CDCLLearn
  CDCLAnalyzeExamples CDCLStep CDCLDecision CDCLCycle.
Import ListNotations.

Example empty_formula_is_sat :
  cycle [] [] [] = SatAnswer [].
Proof. reflexivity. Qed.

Example open_formula_decides :
  cycle [[Pos 0; Pos 1]] [[Pos 0; Pos 1]] [] =
  Moved [[Pos 0; Pos 1]] (decide [] (Pos 0)).
Proof. reflexivity. Qed.

Example after_decision_is_sat :
  cycle [[Pos 0; Pos 1]] [[Pos 0; Pos 1]] (decide [] (Pos 0)) =
  SatAnswer [Pos 0].
Proof. reflexivity. Qed.

Example conflict_is_learned :
  cycle conflict_db conflict_db conflict_trail =
  Moved ([Neg 0] :: conflict_db) (imply [] [Neg 0] (Neg 0)).
Proof. reflexivity. Qed.

Definition conflicting_db : cnf := [[Pos 0]; [Neg 0]].

Example conflicting_first_step :
  cycle conflicting_db conflicting_db [] =
  Moved conflicting_db (imply [] [Pos 0] (Pos 0)).
Proof. reflexivity. Qed.

Example conflicting_second_step :
  cycle conflicting_db conflicting_db (imply [] [Pos 0] (Pos 0)) =
  UnsatAnswer.
Proof. reflexivity. Qed.

Example conflicting_unsat_sound : ~ satisfiable conflicting_db.
Proof.
  apply cycle_unsat_sound with
    (db := conflicting_db) (t := imply [] [Pos 0] (Pos 0)).
  - apply cycle_moved with (db := conflicting_db) (t := []).
    + split; [apply initial_database_sound | constructor].
    + exact conflicting_first_step.
  - exact conflicting_second_step.
Qed.
