From Coq Require Import Lists.List Bool.Bool.
From CoqSat Require Import Literal CNF Assignment Restrict CDCLTrail CDCLPropagate.
Import ListNotations.

(* A variable is free exactly when neither polarity occurs on the trail. *)
Definition free_variable (t : trail) (x : var) : bool :=
  negb (is_true t (Pos x) || is_true t (Neg x)).

Lemma free_variable_fresh t x :
  free_variable t x = true -> fresh x (assigned t).
Proof.
  unfold free_variable, fresh.
  intros Hfree k Hin Heq.
  apply negb_true_iff in Hfree.
  apply orb_false_iff in Hfree as [Hpos Hneg].
  destruct (same_variable_cases k (Pos x) Heq) as [Hk | Hk].
  - subst k. apply is_true_spec in Hin. now rewrite Hpos in Hin.
  - subst k. apply is_true_spec in Hin. simpl in Hin.
    now rewrite Hneg in Hin.
Qed.

Fixpoint pick_clause (t : trail) (c : clause) : option literal :=
  match c with
  | [] => None
  | l :: rest =>
      if free_variable t (variable l) then Some l else pick_clause t rest
  end.

Lemma pick_clause_sound t c l :
  pick_clause t c = Some l ->
  In l c /\ fresh (variable l) (assigned t).
Proof.
  induction c as [| k rest IH]; simpl; [discriminate |].
  destruct (free_variable t (variable k)) eqn:Hfree.
  - intro H. inversion H; subst l.
    split; [now left | now apply free_variable_fresh].
  - intro H. apply IH in H as [Hin Hfresh].
    split; [now right | exact Hfresh].
Qed.

Fixpoint pick_formula (t : trail) (f : cnf) : option literal :=
  match f with
  | [] => None
  | c :: rest =>
      match pick_clause t c with
      | Some l => Some l
      | None => pick_formula t rest
      end
  end.

Lemma pick_formula_sound t f l :
  pick_formula t f = Some l ->
  occurs (variable l) f /\ fresh (variable l) (assigned t).
Proof.
  induction f as [| c rest IH]; simpl; [discriminate |].
  destruct (pick_clause t c) as [k |] eqn:Hpick.
  - intro H. inversion H; subst k.
    apply pick_clause_sound in Hpick as [Hin Hfresh].
    split; [exists c, l; simpl; auto | exact Hfresh].
  - intro H. apply IH in H as [[d [k [Hd [Hk Hvar]]]] Hfresh].
    split; [exists d, k; simpl; auto | exact Hfresh].
Qed.

Inductive decision_result :=
| FoundSat (model : assignment)
| Choose (l : literal)
| NoCandidate.

(* The SAT check evaluates the original CNF, not the learned database.
   A missing decision is explicitly distinct from an UNSAT proof. *)
Definition select (original : cnf) (t : trail) : decision_result :=
  if eval_cnf (complete (assigned t)) original
  then FoundSat (assigned t)
  else match pick_formula t original with
       | Some l => Choose l
       | None => NoCandidate
       end.

Theorem select_sat_sound original db t model :
  valid_trail db t ->
  select original t = FoundSat model ->
  consistent model /\ eval_cnf (complete model) original = true.
Proof.
  intros Htrail. unfold select.
  destruct (eval_cnf (complete (assigned t)) original) eqn:Heval.
  - intro H. inversion H; subst model.
    split; [exact (valid_trail_consistent db t Htrail) | exact Heval].
  - destruct (pick_formula t original); discriminate.
Qed.

Theorem select_decision_sound original db t l :
  valid_trail db t ->
  select original t = Choose l ->
  occurs (variable l) original /\
  valid_trail db (decide t l).
Proof.
  intro Htrail. unfold select.
  destruct (eval_cnf (complete (assigned t)) original);
    [discriminate |].
  destruct (pick_formula t original) as [k |] eqn:Hpick;
    [| discriminate].
  intro H. inversion H; subst k.
  apply pick_formula_sound in Hpick as [Hocc Hfresh].
  split; [exact Hocc | now apply valid_decision].
Qed.
