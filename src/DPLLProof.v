From Coq Require Import Lists.List Bool.Bool.
From CoqSat Require Import Literal CNF Assignment Restrict DPLL.
Import ListNotations.

Record state_ok (original : cnf) (a : assignment) (f : cnf) : Prop := {
  state_consistent : consistent a;
  state_fresh : forall x, occurs x f -> fresh x a;
  state_eval : forall rho, extends rho a -> eval_cnf rho f = eval_cnf rho original
}.

Lemma extends_cons rho l a :
  extends rho (l :: a) <-> eval_literal rho l = true /\ extends rho a.
Proof.
  split.
  - intro H. split; [apply H; now left |].
    intros k Hin. apply H. now right.
  - intros [Hl Ha] k [<- | Hin]; auto.
Qed.

Lemma restrict_state original a f l :
  state_ok original a f -> occurs (variable l) f ->
  state_ok original (l :: a) (restrict f l).
Proof.
  intros [Hcons Hfresh Heval] Hocc. constructor.
  - apply consistent_add_fresh; auto.
  - intros x Hx. apply restrict_occurs in Hx as [Hold Hneq].
    intros k [<- | Hin]; [congruence | exact (Hfresh x Hold k Hin)].
  - intros rho Hext. apply extends_cons in Hext as [Hl Ha].
    now rewrite eval_restrict, Heval.
Qed.

Definition answer_ok original a answer : Prop :=
  match answer with
  | Sat model => incl a model /\ consistent model /\
                 forall rho, extends rho model -> eval_cnf rho original = true
  | Unsat => forall rho, extends rho a -> eval_cnf rho original <> true
  end.

(* A successful child always solves its parent. A failed child suffices
   when every model of the parent had to take this branch. *)
Lemma lift_answer original a l answer :
  answer_ok original (l :: a) answer ->
  (forall rho, extends rho a -> eval_cnf rho original = true ->
               eval_literal rho l = true) ->
  answer_ok original a answer.
Proof.
  destruct answer as [model |]; simpl.
  - intros [Hincl Hmodel] _. split; [| exact Hmodel].
    intros k Hin. apply Hincl. now right.
  - intros Hchild Hforced rho Ha Hsat. apply (Hchild rho); [| exact Hsat].
    apply extends_cons. auto.
Qed.

Lemma search_step_correct original a f descend next (Hnext : valid_action f next) :
  state_ok original a f ->
  (forall l Hocc, answer_ok original (l :: a) (descend l Hocc)) ->
  answer_ok original a (search_step a f descend next Hnext).
Proof.
  intros [Hcons Hfresh Heval] IH. destruct next as [| | l | l]; simpl in *.
  - subst f. split; [apply incl_refl |]. split; [exact Hcons |].
    intros rho Ha. now rewrite <- (Heval rho Ha).
  - intros rho Ha Hsat. rewrite <- (Heval rho Ha) in Hsat.
    apply forallb_forall with (x := []) in Hsat; [discriminate | exact Hnext].
  - apply lift_answer with (l := l); [apply IH |].
    intros rho Ha Hsat. rewrite <- (Heval rho Ha) in Hsat.
    apply forallb_forall with (x := [l]) in Hsat; [| exact Hnext].
    simpl in Hsat. now rewrite orb_false_r in Hsat.
  - specialize (IH l Hnext) as Hfirst.
    destruct (descend l Hnext) as [model |].
    + destruct Hfirst as [Hincl Hmodel]. split; [| exact Hmodel].
      intros k Hin. apply Hincl. now right.
    + apply lift_answer with (l := complement l); [apply IH |].
      intros rho Ha Hsat. rewrite eval_complement.
      destruct (eval_literal rho l) eqn:Hl; [| reflexivity].
      exfalso. apply (Hfirst rho); [now apply extends_cons | exact Hsat].
Qed.

Lemma search_acc_correct original f acc :
  forall a, state_ok original a f -> answer_ok original a (search_acc a f acc).
Proof.
  revert f acc. fix IH 2. intros f [children] a Hstate. simpl.
  apply search_step_correct; [exact Hstate |].
  intros l Hocc. apply IH. now apply restrict_state.
Qed.

Theorem search_correct original a f :
  state_ok original a f -> answer_ok original a (search a f).
Proof. apply search_acc_correct. Qed.

Theorem solve_correct f : answer_ok f [] (solve f).
Proof.
  apply search_correct. constructor.
  - apply consistent_empty.
  - intros x Hocc k Hin. contradiction.
  - reflexivity.
Qed.

Theorem solve_sat_sound f model :
  solve f = Sat model -> consistent model /\
  forall rho, extends rho model -> eval_cnf rho f = true.
Proof.
  intro Hsat. pose proof (solve_correct f) as H. rewrite Hsat in H. exact (proj2 H).
Qed.

Corollary solve_model_correct f model :
  solve f = Sat model -> eval_cnf (complete model) f = true.
Proof.
  intro Hsat. apply solve_sat_sound in Hsat as [Hcons Hmodel].
  apply Hmodel. now apply complete_extends.
Qed.

Theorem solve_unsat_sound f : solve f = Unsat -> ~ satisfiable f.
Proof.
  intros Hunsat [rho Hsat]. pose proof (solve_correct f) as H.
  rewrite Hunsat in H. apply (H rho); [intros k Hin; contradiction | exact Hsat].
Qed.

Theorem solve_complete f : satisfiable f -> exists model, solve f = Sat model.
Proof.
  intro Hsat. destruct (solve f) as [model |] eqn:Hresult.
  - now exists model.
  - exfalso. exact (solve_unsat_sound f Hresult Hsat).
Qed.
