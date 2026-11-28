From Coq Require Import Lists.List Arith.PeanoNat Bool.Bool.
From CoqSat Require Import Literal.
Import ListNotations.

Definition assignment := list literal.

Definition consistent (a : assignment) : Prop :=
  forall l, In l a -> ~ In (complement l) a.

Definition extends (rho : valuation) (a : assignment) : Prop :=
  forall l, In l a -> eval_literal rho l = true.

Definition fresh (x : var) (a : assignment) : Prop :=
  forall l, In l a -> variable l <> x.

Lemma consistent_empty : consistent [].
Proof. intros l Hin. inversion Hin. Qed.

Lemma consistent_add_fresh a l :
  consistent a -> fresh (variable l) a -> consistent (l :: a).
Proof.
  intros Hconsistent Hfresh k [Heq | Hin] [Hopp | Hopp].
  - subst k. destruct l; discriminate.
  - subst k. apply (Hfresh _ Hopp). apply variable_complement.
  - apply (Hfresh _ Hin). rewrite Hopp. symmetry. apply variable_complement.
  - exact (Hconsistent k Hin Hopp).
Qed.

(* Set exactly the positively assigned variables to true. *)
Fixpoint complete (a : assignment) (x : var) : bool :=
  match a with
  | [] => false
  | Pos y :: rest => if Nat.eqb x y then true else complete rest x
  | Neg _ :: rest => complete rest x
  end.

Lemma complete_true_iff a x : complete a x = true <-> In (Pos x) a.
Proof.
  induction a as [| [y | y] rest IH]; simpl.
  - split; [discriminate | contradiction].
  - destruct (Nat.eqb_spec x y) as [-> | Hneq].
    + intuition.
    + rewrite IH. split.
      * now right.
      * intros [Heq | Hin]; [congruence | exact Hin].
  - rewrite IH. split.
    + now right.
    + intros [Heq | Hin]; [discriminate | exact Hin].
Qed.

Theorem complete_extends a : consistent a -> extends (complete a) a.
Proof.
  intros Hconsistent [x | x] Hin; simpl.
  - now apply complete_true_iff.
  - destruct (complete a x) eqn:Hx; [| reflexivity].
    apply complete_true_iff in Hx.
    exfalso. exact (Hconsistent (Neg x) Hin Hx).
Qed.
