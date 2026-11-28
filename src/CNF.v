From Coq Require Import Lists.List.
From CoqSat Require Import Literal.
Import ListNotations.

Definition clause := list literal.
Definition cnf := list clause.

Definition eval_clause (rho : valuation) : clause -> bool :=
  existsb (eval_literal rho).

Definition eval_cnf (rho : valuation) : cnf -> bool :=
  forallb (eval_clause rho).

Definition satisfiable (f : cnf) : Prop :=
  exists rho, eval_cnf rho f = true.

Example empty_cnf rho : eval_cnf rho [] = true.
Proof. reflexivity. Qed.

Example empty_clause_in_cnf rho : eval_cnf rho [[]] = false.
Proof. reflexivity. Qed.
