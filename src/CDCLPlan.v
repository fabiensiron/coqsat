From Coq Require Import Lists.List Lia.
From CoqSat Require Import Literal CNF Assignment CDCLTrail
  CDCLPropagate CDCLLearn CDCLBackjump CDCLAnalyze.
Import ListNotations.

(* Unlike the input CNF, a learned clause is normalized for the
   singleton-list unit scanner. Only repeated identical literals are
   removed; tautological clauses are not changed. *)
Definition normalize (c : clause) : clause := nodup literal_eq_dec c.

Lemma normalize_in c l : In l (normalize c) <-> In l c.
Proof. apply nodup_In. Qed.

Lemma normalize_nodup c : NoDup (normalize c).
Proof. apply NoDup_nodup. Qed.

Theorem normalize_eval rho c :
  eval_clause rho (normalize c) = eval_clause rho c.
Proof.
  unfold eval_clause.
  destruct (existsb (eval_literal rho) (normalize c)) eqn:Hnorm,
           (existsb (eval_literal rho) c) eqn:Horig;
    try reflexivity.
  - apply existsb_exists in Hnorm as [l [Hin Htrue]].
    assert (Hyes : existsb (eval_literal rho) c = true).
    { apply existsb_exists. exists l. split.
      - exact ((proj1 (normalize_in c l)) Hin).
      - exact Htrue. }
    congruence.
  - apply existsb_exists in Horig as [l [Hin Htrue]].
    assert (Hyes : existsb (eval_literal rho) (normalize c) = true).
    { apply existsb_exists. exists l. split.
      - exact ((proj2 (normalize_in c l)) Hin).
      - exact Htrue. }
    congruence.
Qed.

Lemma normalize_entailed original c :
  entailed original c -> entailed original (normalize c).
Proof.
  intros Hentailed rho Hmodel.
  rewrite normalize_eval. exact (Hentailed rho Hmodel).
Qed.

Lemma normalize_falsified t c :
  falsified t c -> falsified t (normalize c).
Proof.
  intros Hfalse l Hin. apply Hfalse.
  exact ((proj1 (normalize_in c l)) Hin).
Qed.

(* Choose the lowest asserting level below [bound]. In particular, an
   unrelated decision between the two involved levels need not be kept. *)
Fixpoint find_asserting (t : trail) (c : clause) (bound : nat)
  : option (nat * literal) :=
  match bound with
  | 0 => None
  | S target =>
      match find_asserting t c target with
      | Some jump => Some jump
      | None =>
          match inspect (backjump target t) c with
          | Unit l => Some (target, l)
          | _ => None
          end
      end
  end.

Lemma find_asserting_sound t c bound target l :
  find_asserting t c bound = Some (target, l) ->
  target < bound /\ inspect (backjump target t) c = Unit l.
Proof.
  induction bound as [| n IH]; simpl; [discriminate |].
  destruct (find_asserting t c n) as [[k u] |] eqn:Hlower.
  - intros H. injection H as <- <-.
    destruct (IH eq_refl) as [Hlt Hunit]. split; [lia | exact Hunit].
  - destruct (inspect (backjump n t) c) eqn:Hinspect; try discriminate.
    intros H. injection H as <- <-. split; [lia | exact Hinspect].
Qed.

Inductive plan_result :=
| NoConflict
| RootUnsat
| Assert (learned : clause) (target : nat) (l : literal)
| Unresolved (learned : clause).

Definition plan_conflict (t : trail) (c : clause) : plan_result :=
  let learned := normalize (analyze t c) in
  match learned with
  | [] => RootUnsat
  | _ =>
      match find_asserting t learned (level t) with
      | Some (target, l) => Assert learned target l
      | None => Unresolved learned
      end
  end.

Definition plan (t : trail) (db : cnf) : plan_result :=
  match scan t db with
  | FoundConflict c => plan_conflict t c
  | NoEvent | FoundUnit _ _ => NoConflict
  end.

Lemma plan_on_conflict t db c :
  scan t db = FoundConflict c -> plan t db = plan_conflict t c.
Proof. intro H. unfold plan. now rewrite H. Qed.

(* Package the two semantic facts shared by the Assert and Unresolved
   outcomes. RootUnsat is handled separately below. *)
Lemma plan_clause_facts original db t raw :
  sound_database original db ->
  valid_trail db t ->
  analyze_scan t db = Some raw ->
  entailed original (normalize raw) /\ falsified t (normalize raw).
Proof.
  intros Hdb Htrail Hscan.
  apply analyze_scan_sound with (original := original) in Hscan
    as [Hentailed Hfalse]; [| exact Hdb | exact Htrail].
  split; [now apply normalize_entailed | now apply normalize_falsified].
Qed.

Theorem plan_root_unsat original db t :
  sound_database original db ->
  valid_trail db t ->
  plan t db = RootUnsat ->
  ~ satisfiable original.
Proof.
  intros Hdb Htrail.
  unfold plan, plan_conflict. destruct (scan t db) as [| c | c l] eqn:Hscan;
    try discriminate.
  destruct (normalize (analyze t c)) as [| k rest] eqn:Hnorm;
    [| destruct (find_asserting t (k :: rest) (level t)) as [[n u] |];
       discriminate].
  intro Hresult. intros [rho Hmodel].
  destruct (plan_clause_facts original db t (analyze t c) Hdb Htrail)
    as [Hentailed _].
  { unfold analyze_scan. now rewrite Hscan. }
  specialize (Hentailed rho Hmodel). now rewrite Hnorm in Hentailed.
Qed.

Theorem plan_assert_sound original db t c target l :
  sound_database original db ->
  valid_trail db t ->
  plan t db = Assert c target l ->
  target < level t /\
  sound_database original (c :: db) /\
  valid_trail (c :: db) (imply (backjump target t) c l) /\
  falsified t c /\
  (forall rho, extends rho (assigned (backjump target t)) ->
     eval_cnf rho original = true -> eval_literal rho l = true).
Proof.
  intros Hdb Htrail.
  unfold plan, plan_conflict. destruct (scan t db) as [| conflict | reason u] eqn:Hscan;
    try discriminate.
  destruct (normalize (analyze t conflict)) as [| k rest] eqn:Hnorm; [discriminate |].
  destruct (find_asserting t (k :: rest) (level t)) as [[n u] |] eqn:Hfind;
    [| discriminate].
  intro Hresult. inversion Hresult; subst c target l.
  destruct (plan_clause_facts original db t (analyze t conflict) Hdb Htrail)
    as [Hentailed Hfalse].
  { unfold analyze_scan. now rewrite Hscan. }
  rewrite Hnorm in Hentailed, Hfalse.
  apply find_asserting_sound in Hfind as [Hsmaller Hunit].
  split; [exact Hsmaller |].
  assert (Hscan_unit :
    scan (backjump n t) ((k :: rest) :: db) = FoundUnit (k :: rest) u).
  { simpl. now rewrite Hunit. }
  destruct (assert_after_backjump original db t n (k :: rest) u
    Hdb Hentailed Htrail Hscan_unit) as [Hdb' [Htrail' Hforced]].
  repeat split; assumption.
Qed.

Theorem plan_unresolved_sound original db t c :
  sound_database original db ->
  valid_trail db t ->
  plan t db = Unresolved c ->
  entailed original c /\ falsified t c.
Proof.
  intros Hdb Htrail.
  unfold plan, plan_conflict. destruct (scan t db) as [| conflict | reason u] eqn:Hscan;
    try discriminate.
  destruct (normalize (analyze t conflict)) as [| k rest] eqn:Hnorm; [discriminate |].
  destruct (find_asserting t (k :: rest) (level t)) as [[n u] |];
    [discriminate |].
  intro Hresult. inversion Hresult; subst c.
  destruct (plan_clause_facts original db t (analyze t conflict) Hdb Htrail)
    as [Hentailed Hfalse].
  { unfold analyze_scan. now rewrite Hscan. }
  now rewrite Hnorm in Hentailed, Hfalse.
Qed.
