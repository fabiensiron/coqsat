From Coq Require Import Bool.Bool.
From Coq Require Import Arith.PeanoNat.

Definition var := nat.
Definition valuation := var -> bool.

Inductive literal :=
| Pos (x : var)
| Neg (x : var).

Definition literal_eq_dec (l k : literal) : {l = k} + {l <> k}.
Proof. decide equality; apply Nat.eq_dec. Defined.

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

Lemma same_variable_cases k l :
  variable k = variable l -> k = l \/ k = complement l.
Proof. destruct k, l; simpl; intros ->; auto. Qed.

Lemma eval_complement rho l :
  eval_literal rho (complement l) = negb (eval_literal rho l).
Proof. destruct l; simpl; now rewrite ?negb_involutive. Qed.
