From Coq Require Import Lists.List Lia.
From CoqSat Require Import Literal CNF.
Import ListNotations.

Fixpoint restrict (f : cnf) (l : literal) : cnf :=
  match f with
  | [] => []
  | c :: rest =>
      if in_dec literal_eq_dec l c then restrict rest l
      else remove literal_eq_dec (complement l) c :: restrict rest l
  end.

Lemma clause_with_true_literal rho c l :
  In l c -> eval_literal rho l = true -> eval_clause rho c = true.
Proof.
  intros Hin Htrue. apply existsb_exists. now exists l.
Qed.

Lemma remove_false_literal rho c k :
  eval_literal rho k = false ->
  eval_clause rho (remove literal_eq_dec k c) = eval_clause rho c.
Proof.
  intro Hfalse. induction c as [| h rest IH]; simpl.
  - reflexivity.
  - destruct (literal_eq_dec k h) as [<- | Hneq]; simpl.
    + now rewrite Hfalse.
    + now rewrite IH.
Qed.

Theorem eval_restrict rho f l :
  eval_literal rho l = true ->
  eval_cnf rho (restrict f l) = eval_cnf rho f.
Proof.
  intro Htrue. induction f as [| c rest IH]; simpl.
  - reflexivity.
  - destruct (in_dec literal_eq_dec l c) as [Hin | Habsent].
    + now rewrite (clause_with_true_literal rho c l Hin Htrue).
    + simpl. rewrite IH, remove_false_literal; [reflexivity |].
      now rewrite eval_complement, Htrue.
Qed.

Definition occurs (x : var) (f : cnf) : Prop :=
  exists c k, In c f /\ In k c /\ variable k = x.

(* Trace any surviving occurrence back to its input clause. *)
Lemma restrict_occurs x f l :
  occurs x (restrict f l) -> occurs x f /\ x <> variable l.
Proof.
  induction f as [| c rest IH]; simpl.
  - intros [d [k [Hin _]]]. contradiction.
  - intros [d [k [Hd [Hk Hx]]]].
    assert (tail_case : In d (restrict rest l) ->
             occurs x (c :: rest) /\ x <> variable l).
    { intro Hin.
      assert (Hrest : occurs x (restrict rest l)) by (exists d, k; auto).
      destruct (IH Hrest) as [[e [j [He Hj]]] Hneq].
      split; [exists e, j; simpl; auto | exact Hneq]. }
    destruct (in_dec literal_eq_dec l c) as [Hin | Habsent].
    + now apply tail_case.
    + destruct Hd as [<- | Hd]; [| now apply tail_case].
      apply in_remove in Hk as [Hin Hnotopp].
      split.
      * exists c, k. simpl. auto.
      * intros Heq. rewrite <- Hx in Heq.
        destruct (same_variable_cases k l Heq) as [-> | ->]; contradiction.
Qed.

Corollary restrict_variable_absent f l : ~ occurs (variable l) (restrict f l).
Proof. intro Hin. apply restrict_occurs in Hin. tauto. Qed.

Fixpoint literal_count (f : cnf) : nat :=
  match f with
  | [] => 0
  | c :: rest => length c + literal_count rest
  end.

Lemma restrict_count_le f l : literal_count (restrict f l) <= literal_count f.
Proof.
  induction f as [| c rest IH]; simpl; [lia |].
  destruct (in_dec literal_eq_dec l c); simpl; [lia |].
  pose proof (remove_length_le literal_eq_dec c (complement l)). lia.
Qed.

Theorem restrict_count_lt f l :
  occurs (variable l) f -> literal_count (restrict f l) < literal_count f.
Proof.
  induction f as [| c rest IH]; intros [d [k [Hd [Hk Hvar]]]].
  - contradiction.
  - simpl. destruct (in_dec literal_eq_dec l c) as [Hin | Habsent].
    + (* Dropping a clause containing l saves at least one occurrence. *)
      pose proof (restrict_count_le rest l).
      destruct c; [contradiction | simpl; lia].
    + simpl. destruct Hd as [<- | Hd].
      * destruct (same_variable_cases k l Hvar) as [-> | ->]; [contradiction |].
        pose proof (remove_length_lt literal_eq_dec c (complement l) Hk).
        pose proof (restrict_count_le rest l). lia.
      * assert (Hrest : occurs (variable l) rest) by (exists d, k; auto).
        specialize (IH Hrest).
        pose proof (remove_length_le literal_eq_dec c (complement l)). lia.
Qed.

Example restrict_duplicates_and_tautology :
  restrict [[Neg 0; Neg 0; Pos 1]; [Neg 0; Pos 0]; [Neg 0]] (Pos 0)
  = [[Pos 1]; []].
Proof. reflexivity. Qed.
