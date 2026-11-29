From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF CDCLTrail CDCLPropagate CDCLLearn.
Import ListNotations.

Definition premise_db : cnf :=
  [[Pos 0; Pos 1]; [Neg 0; Pos 2]].

Example first_resolution :
  resolve (Pos 0) [Pos 0; Pos 1] [Neg 0; Pos 2] = [Pos 1; Pos 2].
Proof. reflexivity. Qed.

Example resolvent_derivable :
  derivable premise_db [Pos 1; Pos 2].
Proof.
  change (derivable premise_db
            (resolve (Pos 0) [Pos 0; Pos 1] [Neg 0; Pos 2])).
  apply resolution_step.
  - apply input_clause. now left.
  - apply input_clause. now right; left.
  - now left.
  - now left.
Qed.

Example learned_database_sound :
  sound_database premise_db ([Pos 1; Pos 2] :: premise_db).
Proof.
  apply add_derived.
  - apply initial_database_sound.
  - apply resolvent_derivable.
Qed.

Example conflicting_units_derive_empty :
  derivable [[Pos 0]; [Neg 0]] [].
Proof.
  change (derivable [[Pos 0]; [Neg 0]]
            (resolve (Pos 0) [Pos 0] [Neg 0])).
  apply resolution_step.
  - apply input_clause. now left.
  - apply input_clause. now right; left.
  - now left.
  - now left.
Qed.

Example learned_empty_clause_conflicts :
  scan [] [[]; [Pos 0]; [Neg 0]] = FoundConflict [].
Proof. reflexivity. Qed.
