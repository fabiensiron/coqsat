From Coq Require Import Lists.List Arith.PeanoNat Lia.
From CoqSat Require Import Literal CNF Assignment CDCLTrail CDCLPropagate CDCLLearn.
Import ListNotations.

(* The trail is newest-first. A valid trail's recorded levels decrease
   towards the tail, so this operation retains an older suffix. *)
Fixpoint backjump (target : nat) (t : trail) : trail :=
  match t with
  | [] => []
  | e :: older =>
      if Nat.leb (decision_level e) target
      then t
      else backjump target older
  end.

Theorem backjump_valid db t target :
  valid_trail db t -> valid_trail db (backjump target t).
Proof.
  intro Hvalid. induction Hvalid as
    [| t l Hvalid IH Hfresh | t c l Hvalid IH Hfresh Hin Hforce].
  - constructor.
  - change (valid_trail db
        (if Nat.leb (S (level t)) target then decide t l else backjump target t)).
    destruct (Nat.leb (S (level t)) target).
    + now apply valid_decision.
    + exact IH.
  - change (valid_trail db
        (if Nat.leb (level t) target then imply t c l else backjump target t)).
    destruct (Nat.leb (level t) target).
    + now apply valid_implied.
    + exact IH.
Qed.

Theorem backjump_level db t target :
  valid_trail db t -> level (backjump target t) <= target.
Proof.
  intro Hvalid. induction Hvalid as
    [| t l Hvalid IH Hfresh | t c l Hvalid IH Hfresh Hin Hforce].
  - simpl. apply Nat.le_0_l.
  - change (level
        (if Nat.leb (S (level t)) target then decide t l else backjump target t)
        <= target).
    destruct (Nat.leb (S (level t)) target) eqn:Hkeep.
    + rewrite level_decide. now apply Nat.leb_le.
    + exact IH.
  - change (level
        (if Nat.leb (level t) target then imply t c l else backjump target t)
        <= target).
    destruct (Nat.leb (level t) target) eqn:Hkeep.
    + rewrite level_imply. now apply Nat.leb_le.
    + exact IH.
Qed.

Corollary backjump_strict db t target :
  valid_trail db t ->
  target < level t ->
  level (backjump target t) < level t.
Proof.
  intros Hvalid Htarget.
  pose proof (backjump_level db t target Hvalid). lia.
Qed.

Theorem backjump_stable db t target :
  valid_trail db t -> level t <= target -> backjump target t = t.
Proof.
  intros Hvalid. induction Hvalid as
    [| t l Hvalid IH Hfresh | t c l Hvalid IH Hfresh Hin Hforce].
  - reflexivity.
  - rewrite level_decide. intro Hle.
    change ((if Nat.leb (S (level t)) target then decide t l
             else backjump target t) = decide t l).
    assert (Htest : Nat.leb (S (level t)) target = true)
      by (apply Nat.leb_le; exact Hle).
    now rewrite Htest.
  - rewrite level_imply. intro Hle.
    change ((if Nat.leb (level t) target then imply t c l
             else backjump target t) = imply t c l).
    assert (Htest : Nat.leb (level t) target = true)
      by (apply Nat.leb_le; exact Hle).
    now rewrite Htest.
Qed.

(* Discarded decisions weaken the assignment: every extension of the old
   trail still extends the retained suffix. *)
Theorem backjump_assigned_incl target t :
  incl (assigned (backjump target t)) (assigned t).
Proof.
  induction t as [| e older IH]; [apply incl_refl |].
  change (incl (assigned
    (if Nat.leb (decision_level e) target then e :: older
     else backjump target older)) (assigned (e :: older))).
  destruct (Nat.leb (decision_level e) target).
  - apply incl_refl.
  - intros l Hin. simpl. right. exact (IH l Hin).
Qed.

Corollary backjump_extends rho target t :
  extends rho (assigned t) ->
  extends rho (assigned (backjump target t)).
Proof.
  intros Hext l Hin. apply Hext.
  exact (backjump_assigned_incl target t l Hin).
Qed.

(* An entailed learned clause can be added without invalidating older
   reasons. A scan after the jump checks that the clause is asserting;
   this is a condition on a future conflict-analysis algorithm, not an
   assumption that every learned clause is asserting. *)
Theorem assert_after_backjump original db t target c l :
  sound_database original db ->
  entailed original c ->
  valid_trail db t ->
  scan (backjump target t) (c :: db) = FoundUnit c l ->
  sound_database original (c :: db) /\
  valid_trail (c :: db) (imply (backjump target t) c l) /\
  (forall rho,
      extends rho (assigned (backjump target t)) ->
      eval_cnf rho original = true ->
      eval_literal rho l = true).
Proof.
  intros Hdb Hentailed Htrail Hunit.
  pose proof (add_entailed original db c Hdb Hentailed) as Hdb'.
  split; [exact Hdb' |].
  split.
  - apply scan_unit_valid with (c := c); [| exact Hunit].
    apply valid_trail_add. now apply backjump_valid.
  - intros rho Hext Hmodel.
    exact (learned_reason_forces_original original (c :: db)
             (backjump target t) c l rho Hdb' Hunit Hext Hmodel).
Qed.
