From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF Assignment CDCLTrail CDCLBackjump
  CDCLCycle CDCL CDCLCycleExamples.
Import ListNotations.

Definition valid_model (f : cnf) : bool :=
  match CDCL.solve f with
  | Sat model => eval_cnf (complete model) f
  | Unsat => false
  end.

(* Lazy reduction does not eagerly evaluate the finite termination measure. *)
Example solver_empty : CDCL.solve [] = Sat [].
Proof. lazy. reflexivity. Qed.

Example solver_empty_clause : CDCL.solve [[Pos 0]; []] = Unsat.
Proof. lazy. reflexivity. Qed.

Example solver_conflicting_units : CDCL.solve conflicting_db = Unsat.
Proof. lazy. reflexivity. Qed.

Example solver_propagation_chain :
  valid_model [[Pos 0]; [Neg 0; Pos 1]; [Neg 1; Pos 2]] = true.
Proof. lazy. reflexivity. Qed.

Example solver_duplicates_and_tautology :
  valid_model [[Pos 0; Pos 0]; [Pos 0; Neg 0]] = true.
Proof. lazy. reflexivity. Qed.

Example solver_both_branches_fail :
  CDCL.solve [[Pos 0; Pos 1]; [Pos 0; Neg 1]; [Neg 0; Pos 1]; [Neg 0; Neg 1]] =
  Unsat.
Proof. lazy. reflexivity. Qed.

(* Decisions 0 and 2 force both polarities of 3. Decision 1 is unrelated.
   The tautologies expose the decision order without adding constraints. *)
Definition skip_db : cnf :=
  [[Pos 0; Neg 0]; [Pos 1; Neg 1]; [Pos 2; Neg 2];
   [Neg 0; Neg 2; Pos 3]; [Neg 0; Neg 2; Neg 3]].

Definition skip_1 := decide [] (Pos 0).
Definition skip_2 := decide skip_1 (Pos 1).
Definition skip_3 := decide skip_2 (Pos 2).
Definition skip_conflict := imply skip_3 [Neg 0; Neg 2; Pos 3] (Pos 3).

Example reachable_nonchronological_jump :
  cycle skip_db skip_db [] = Moved skip_db skip_1 /\
  cycle skip_db skip_db skip_1 = Moved skip_db skip_2 /\
  cycle skip_db skip_db skip_2 = Moved skip_db skip_3 /\
  cycle skip_db skip_db skip_3 = Moved skip_db skip_conflict /\
  cycle skip_db skip_db skip_conflict =
    Moved ([Neg 0; Neg 2] :: skip_db) (imply skip_1 [Neg 0; Neg 2] (Neg 2)).
Proof. repeat split; reflexivity. Qed.

Example solver_after_nonchronological_jump : valid_model skip_db = true.
Proof. lazy. reflexivity. Qed.
