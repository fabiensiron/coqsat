From Coq Require Import Bool.Bool.

Definition var := nat.
Definition valuation := var -> bool.

Inductive literal :=
| Pos (x : var)
| Neg (x : var).

Definition variable (l : literal) : var :=
  match l with Pos x | Neg x => x end.

Definition complement (l : literal) : literal :=
  match l with Pos x => Neg x | Neg x => Pos x end.

Definition eval_literal (rho : valuation) (l : literal) : bool :=
  match l with Pos x => rho x | Neg x => negb (rho x) end.

Lemma complement_involutive l : complement (complement l) = l.
Proof. destruct l; reflexivity. Qed.

Lemma variable_complement l : variable (complement l) = variable l.
Proof. destruct l; reflexivity. Qed.

Lemma eval_complement rho l :
  eval_literal rho (complement l) = negb (eval_literal rho l).
Proof. destruct l; simpl; now rewrite ?negb_involutive. Qed.
