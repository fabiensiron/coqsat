From Coq Require Import Lists.List Arith.PeanoNat Lia.
From CoqSat Require Import Literal CNF Assignment CDCLTrail CDCLBackjump.
Import ListNotations.

Definition alphabet (original : cnf) : list literal :=
  concat original ++ map complement (concat original).

Lemma alphabet_complement original l :
  In l (alphabet original) -> In (complement l) (alphabet original).
Proof.
  unfold alphabet. rewrite !in_app_iff. intros [Hin | Hin].
  - right. now apply in_map.
  - left. apply in_map_iff in Hin as [k [<- Hk]].
    now rewrite complement_involutive.
Qed.

Lemma input_in_alphabet original c l :
  In c original -> In l c -> In l (alphabet original).
Proof.
  intros Hc Hl. apply in_app_iff. left.
  apply in_concat. now exists c.
Qed.

Lemma assigned_nodup db t :
  valid_trail db t -> NoDup (assigned t).
Proof.
  intro Hvalid. induction Hvalid as
    [| t l Hvalid IH Hfresh | t reason l Hvalid IH Hfresh Hreason Hforce].
  - constructor.
  - rewrite assigned_decide. constructor; [| exact IH].
    intro Hin. exact (Hfresh l Hin eq_refl).
  - rewrite assigned_imply. constructor; [| exact IH].
    intro Hin. exact (Hfresh l Hin eq_refl).
Qed.

Lemma trail_length_bound db t letters :
  valid_trail db t -> incl (assigned t) letters -> length t <= length letters.
Proof.
  intros Hvalid Hsub.
  pose proof (NoDup_incl_length (assigned_nodup db t Hvalid) Hsub) as H.
  now unfold assigned in H; rewrite length_map in H.
Qed.

(* This finite enumeration occurs only in the termination measure.
   It is not evaluated by the extracted solver. NoDup clauses over [letters]
   have length at most [length letters], so the enumeration covers them. *)
Fixpoint words (letters : list literal) (bound : nat) : list clause :=
  match bound with
  | 0 => [[]]
  | S n => [] :: flat_map (fun l => map (cons l) (words letters n)) letters
  end.

Lemma words_cover letters bound c :
  incl c letters -> length c <= bound -> In c (words letters bound).
Proof.
  revert c. induction bound as [| n IH]; intros [| l rest] Hsub Hlen;
    simpl in *; try lia; try now left.
  right. apply in_flat_map. exists l. split.
  - apply Hsub. now left.
  - apply in_map. apply IH; [| lia].
    intros k Hk. apply Hsub. now right.
Qed.

Definition missing (letters : list literal) (db : cnf) : list clause :=
  filter (fun c => if in_dec (list_eq_dec literal_eq_dec) c db then false else true)
    (words letters (length letters)).

Lemma missing_add_lt letters db c :
  NoDup c -> incl c letters -> ~ In c db ->
  length (missing letters (c :: db)) < length (missing letters db).
Proof.
  intros Hnodup Hsub Hnew.
  assert (Hfiltered : missing letters (c :: db) =
              remove (list_eq_dec literal_eq_dec) c (missing letters db)).
  { unfold missing. induction (words letters (length letters)) as [| h rest IH];
      [reflexivity |].
    cbn [filter].
    destruct (in_dec (list_eq_dec literal_eq_dec) h (c :: db)) as [Hadded | Hadded],
             (in_dec (list_eq_dec literal_eq_dec) h db) as [Hold | Hold].
    - exact IH.
    - destruct Hadded as [<- | Hin]; [| contradiction].
      cbn [remove].
      destruct (list_eq_dec literal_eq_dec c c); [exact IH | contradiction].
    - exfalso. apply Hadded. now right.
    - cbn [remove].
      destruct (list_eq_dec literal_eq_dec c h) as [<- | Hneq].
      + exfalso. apply Hadded. now left.
      + now rewrite IH. }
  rewrite Hfiltered. apply remove_length_lt.
  unfold missing. apply filter_In. split.
  - apply words_cover; [exact Hsub | now apply NoDup_incl_length].
  - destruct (in_dec (list_eq_dec literal_eq_dec) c db); [contradiction | reflexivity].
Qed.

Definition search_measure (original db : cnf) (t : trail) : nat :=
  let letters := alphabet original in
  S (length letters) * length (missing letters db) + (length letters - length t).

Lemma measure_extend original db t e :
  length t < length (alphabet original) ->
  search_measure original db (e :: t) < search_measure original db t.
Proof. unfold search_measure. cbn [length]. lia. Qed.

Lemma measure_learn original db t c t' :
  NoDup c -> incl c (alphabet original) -> ~ In c db ->
  search_measure original (c :: db) t' < search_measure original db t.
Proof.
  intros Hnodup Hsub Hnew.
  pose proof (missing_add_lt (alphabet original) db c Hnodup Hsub Hnew).
  unfold search_measure. nia.
Qed.
