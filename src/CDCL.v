From Coq Require Import Lists.List Arith.Wf_nat.
From CoqSat Require Import CNF Assignment CDCLTrail CDCLCycle
  CDCLBound CDCLSearchProof.
Import ListNotations.

Inductive result := Sat (model : assignment) | Unsat.

Definition state := (cnf * trail)%type.

Definition smaller (original : cnf) : state -> state -> Prop :=
  ltof state (fun s => search_measure original (fst s) (snd s)).

(* One computational case split. The equality connects the branch to the
   proved transition; all its uses, including the decrease, erase to OCaml. *)
Definition run_move original db t (Hok : search_ok original db t)
    (descend : forall s, smaller original s (db, t) ->
                         search_ok original (fst s) (snd s) -> result)
    (move : move_result) : cycle original db t = move -> result :=
  match move with
  | Moved db' t' => fun Hmove =>
      let Hnext := cycle_decreases original db t db' t' Hok Hmove in
      descend (db', t') (proj2 Hnext) (proj1 Hnext)
  | SatAnswer model => fun _ => Sat model
  | UnsatAnswer => fun _ => Unsat
  | BlockedConflict c => fun Hmove =>
      False_rect _ (cycle_not_blocked_conflict original db t c Hok Hmove)
  | BlockedDecision => fun Hmove =>
      False_rect _ (cycle_not_blocked_decision original db t Hok Hmove)
  | InternalMismatch => fun Hmove =>
      False_rect _ (cycle_no_mismatch original db t Hmove)
  end.

Fixpoint search_acc original s (acc : Acc (smaller original) s)
    (Hok : search_ok original (fst s) (snd s)) {struct acc} : result :=
  match acc with
  | Acc_intro _ below =>
      run_move original (fst s) (snd s) Hok
        (fun s' Hlt Hnext => search_acc original s' (below s' Hlt) Hnext)
        (cycle original (fst s) (snd s)) eq_refl
  end.

Definition solve (original : cnf) : result :=
  search_acc original (original, [])
    (well_founded_ltof state (fun s => search_measure original (fst s) (snd s)) _)
    (initial_search_ok original).

Definition answer_ok original answer : Prop :=
  match answer with
  | Sat model => consistent model /\
      forall rho, extends rho model -> eval_cnf rho original = true
  | Unsat => ~ satisfiable original
  end.

Lemma run_move_correct original db t Hok descend move Hmove :
  (forall s Hlt Hstate, answer_ok original (descend s Hlt Hstate)) ->
  answer_ok original (run_move original db t Hok descend move Hmove).
Proof.
  intro Hdescend. destruct move; cbn [run_move].
  - apply Hdescend.
  - exact (cycle_sat_extends original db t model (search_invariant _ _ _ Hok) Hmove).
  - exact (cycle_unsat_sound original db t (search_invariant _ _ _ Hok) Hmove).
  - exfalso. exact (cycle_not_blocked_conflict original db t learned Hok Hmove).
  - exfalso. exact (cycle_not_blocked_decision original db t Hok Hmove).
  - exfalso. exact (cycle_no_mismatch original db t Hmove).
Qed.

Lemma search_acc_correct original s acc Hok :
  answer_ok original (search_acc original s acc Hok).
Proof.
  revert s acc Hok. fix IH 2. intros s [below] Hok.
  cbn [search_acc]. apply run_move_correct.
  intros s' Hlt Hstate. apply IH.
Qed.

Theorem solve_correct f : answer_ok f (solve f).
Proof. apply search_acc_correct. Qed.

Theorem solve_sat_sound f model :
  solve f = Sat model -> consistent model /\
  forall rho, extends rho model -> eval_cnf rho f = true.
Proof. intro H. pose proof (solve_correct f) as Hok. now rewrite H in Hok. Qed.

Corollary solve_model_correct f model :
  solve f = Sat model -> eval_cnf (complete model) f = true.
Proof.
  intro H. apply solve_sat_sound in H as [Hcons Hmodel].
  apply Hmodel. now apply complete_extends.
Qed.

Theorem solve_unsat_sound f : solve f = Unsat -> ~ satisfiable f.
Proof. intro H. pose proof (solve_correct f) as Hok. now rewrite H in Hok. Qed.

Theorem solve_complete f : satisfiable f -> exists model, solve f = Sat model.
Proof.
  intro Hsat. destruct (solve f) as [model |] eqn:Hsolve.
  - now exists model.
  - exfalso. exact (solve_unsat_sound f Hsolve Hsat).
Qed.
