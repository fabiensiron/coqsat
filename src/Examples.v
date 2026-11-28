From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF Assignment DPLL.
Import ListNotations.

(* Check the computed assignment against the input, including clauses
   removed during propagation. *)
Definition returns_model (f : cnf) : bool :=
  match solve f with
  | Sat model => eval_cnf (complete model) f
  | Unsat => false
  end.

Example solve_empty : solve [] = Sat [].
Proof. reflexivity. Qed.

Example solve_empty_clause : solve [[Pos 0]; []] = Unsat.
Proof. reflexivity. Qed.

Example solve_conflicting_units : solve [[Pos 0]; [Neg 0]] = Unsat.
Proof. vm_compute. reflexivity. Qed.

Example solve_chain :
  returns_model [[Pos 0]; [Neg 0; Pos 1]; [Neg 1; Pos 2]] = true.
Proof. vm_compute. reflexivity. Qed.

(* The first decision (Pos 0) leaves contradictory units on variable 2.
   Its complement works, provided the solver also propagates Pos 1. *)
Definition backtrack_case : cnf :=
  [[Pos 0; Pos 1]; [Neg 0; Pos 2]; [Neg 0; Neg 2]].

Example solve_backtracks : solve backtrack_case = Sat [Pos 1; Neg 0].
Proof. vm_compute. reflexivity. Qed.

Example backtrack_model_valid : returns_model backtrack_case = true.
Proof. vm_compute. reflexivity. Qed.

Example solve_both_branches_fail :
  solve [[Pos 0; Pos 1]; [Pos 0; Neg 1]; [Neg 0; Pos 1]; [Neg 0; Neg 1]] = Unsat.
Proof. vm_compute. reflexivity. Qed.

Example solve_duplicates_and_tautology :
  returns_model [[Pos 0; Pos 0]; [Neg 0; Pos 0]] = true.
Proof. vm_compute. reflexivity. Qed.
