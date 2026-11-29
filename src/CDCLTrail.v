From Coq Require Import Lists.List Bool.Bool.
From CoqSat Require Import Literal CNF Assignment.
Import ListNotations.

(* Newest entry first. A reason is a clause of the current database, not a
   restricted clause; later learning must prove that database sound. *)
Inductive origin :=
| Decision
| Implied (reason : clause).

Record entry := {
  chosen : literal;
  decision_level : nat;
  source : origin
}.

Definition trail := list entry.
Definition assigned (t : trail) : assignment := map chosen t.

Definition is_decision (e : entry) : bool :=
  match source e with Decision => true | Implied _ => false end.

Definition level (t : trail) : nat := length (filter is_decision t).

(* All other, distinct literals of the reason are false in the older trail.
   Repeated occurrences of [l] need not be removed. *)
Definition forces (t : trail) (c : clause) (l : literal) : Prop :=
  In l c /\
  forall k, In k c -> k <> l -> In (complement k) (assigned t).

Definition falsified (t : trail) (c : clause) : Prop :=
  forall k, In k c -> In (complement k) (assigned t).

Definition decide (t : trail) (l : literal) : trail :=
  {| chosen := l; decision_level := S (level t); source := Decision |} :: t.

Definition imply (t : trail) (c : clause) (l : literal) : trail :=
  {| chosen := l; decision_level := level t; source := Implied c |} :: t.

Inductive valid_trail (database : cnf) : trail -> Prop :=
| valid_empty : valid_trail database []
| valid_decision : forall t l,
    valid_trail database t ->
    fresh (variable l) (assigned t) ->
    valid_trail database (decide t l)
| valid_implied : forall t c l,
    valid_trail database t ->
    fresh (variable l) (assigned t) ->
    In c database ->
    forces t c l ->
    valid_trail database (imply t c l).

Lemma assigned_decide t l : assigned (decide t l) = l :: assigned t.
Proof. reflexivity. Qed.

Lemma assigned_imply t c l : assigned (imply t c l) = l :: assigned t.
Proof. reflexivity. Qed.

Lemma level_decide t l : level (decide t l) = S (level t).
Proof. reflexivity. Qed.

Lemma level_imply t c l : level (imply t c l) = level t.
Proof. reflexivity. Qed.

Theorem valid_trail_consistent db t :
  valid_trail db t -> consistent (assigned t).
Proof.
  intro Hvalid. induction Hvalid; simpl;
    auto using consistent_empty, consistent_add_fresh.
Qed.

Lemma complement_assigned_false rho t k :
  extends rho (assigned t) ->
  In (complement k) (assigned t) ->
  eval_literal rho k = false.
Proof.
  intros Hext Hin.
  specialize (Hext (complement k) Hin).
  rewrite eval_complement, negb_true_iff in Hext.
  exact Hext.
Qed.

Theorem reason_forces rho t c l :
  extends rho (assigned t) ->
  forces t c l ->
  eval_clause rho c = true ->
  eval_literal rho l = true.
Proof.
  intros Hext [Hin Hothers] Hclause.
  apply existsb_exists in Hclause as [k [Hk Htrue]].
  destruct (literal_eq_dec k l) as [-> | Hneq]; [exact Htrue |].
  pose proof (complement_assigned_false rho t k Hext (Hothers k Hk Hneq)).
  congruence.
Qed.

Theorem implied_in_every_model db t c l rho :
  In c db ->
  forces t c l ->
  extends rho (assigned t) ->
  eval_cnf rho db = true ->
  eval_literal rho l = true.
Proof.
  intros Hin Hforce Hext Hmodel.
  apply (reason_forces rho t c l Hext Hforce).
  apply forallb_forall with (x := c) in Hmodel; assumption.
Qed.

Theorem conflict_excludes_model db t c rho :
  In c db ->
  falsified t c ->
  extends rho (assigned t) ->
  eval_cnf rho db <> true.
Proof.
  intros Hin Hfalse Hext Hmodel.
  apply forallb_forall with (x := c) in Hmodel; [| exact Hin].
  apply existsb_exists in Hmodel as [k [Hk Htrue]].
  pose proof (complement_assigned_false rho t k Hext (Hfalse k Hk)).
  congruence.
Qed.
