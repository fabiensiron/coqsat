From Coq Require Import Lists.List Bool.Bool.
From CoqSat Require Import Literal CNF Assignment Restrict CDCLTrail CDCLPropagate.
Import ListNotations.

(* One resolution step deletes every occurrence of the pivot from the
   first parent and every occurrence of its complement from the second. *)
Definition resolve (pivot : literal) (left right : clause) : clause :=
  remove literal_eq_dec pivot left ++
  remove literal_eq_dec (complement pivot) right.

(* Resolution needs no assumption about duplicates or tautologies.
   If the pivot is true, the right parent stays true after removing its
   false complement; otherwise the left parent stays true. *)
Theorem resolve_sound rho pivot left right :
  eval_clause rho left = true ->
  eval_clause rho right = true ->
  eval_clause rho (resolve pivot left right) = true.
Proof.
  intros Hleft Hright. unfold resolve. unfold eval_clause at 1.
  rewrite existsb_app.
  change (eval_clause rho (remove literal_eq_dec pivot left) ||
          eval_clause rho (remove literal_eq_dec (complement pivot) right) = true).
  destruct (eval_literal rho pivot) eqn:Hpivot.
  - assert (Hfalse : eval_literal rho (complement pivot) = false)
      by (now rewrite eval_complement, Hpivot).
    rewrite (remove_false_literal rho right (complement pivot) Hfalse).
    now rewrite Hright, orb_true_r.
  - rewrite (remove_false_literal rho left pivot Hpivot).
    now rewrite Hleft.
Qed.

(* A derivation records how a clause follows from the original formula.
   The two pivot-membership premises will matter for future conflict
   analysis and progress, even though resolve_sound itself is stronger. *)
Inductive derivable (original : cnf) : clause -> Prop :=
| input_clause : forall c, In c original -> derivable original c
| resolution_step : forall pivot left right,
    derivable original left ->
    derivable original right ->
    In pivot left ->
    In (complement pivot) right ->
    derivable original (resolve pivot left right).

Definition entailed (original : cnf) (c : clause) : Prop :=
  forall rho, eval_cnf rho original = true -> eval_clause rho c = true.

Theorem derivable_entailed original c :
  derivable original c -> entailed original c.
Proof.
  intro Hproof. induction Hproof as
    [c Hin | pivot left right Hleft IHleft Hright IHright _ _].
  - intros rho Hmodel.
    apply forallb_forall with (x := c) in Hmodel; assumption.
  - intros rho Hmodel.
    apply resolve_sound.
    + exact (IHleft rho Hmodel).
    + exact (IHright rho Hmodel).
Qed.

Corollary derive_empty_unsat original :
  derivable original [] -> ~ satisfiable original.
Proof.
  intros Hproof [rho Hmodel].
  pose proof (derivable_entailed original [] Hproof rho Hmodel).
  discriminate.
Qed.

(* The active database may contain clauses not present in the original CNF.
   Every model of the original must still satisfy all active clauses. *)
Definition sound_database (original db : cnf) : Prop :=
  forall rho, eval_cnf rho original = true -> eval_cnf rho db = true.

Theorem initial_database_sound original : sound_database original original.
Proof. intros rho Hmodel. exact Hmodel. Qed.

Theorem add_entailed original db c :
  sound_database original db ->
  entailed original c ->
  sound_database original (c :: db).
Proof.
  intros Hdb Hc rho Hmodel. simpl.
  rewrite (Hc rho Hmodel), (Hdb rho Hmodel). reflexivity.
Qed.

Corollary add_derived original db c :
  sound_database original db ->
  derivable original c ->
  sound_database original (c :: db).
Proof.
  intros Hdb Hderived. apply add_entailed; [exact Hdb |].
  now apply derivable_entailed.
Qed.

Theorem resolve_database_sound original db pivot left right :
  sound_database original db ->
  In left db ->
  In right db ->
  sound_database original (resolve pivot left right :: db).
Proof.
  intros Hdb Hleft Hright. apply add_entailed; [exact Hdb |].
  intros rho Hmodel.
  specialize (Hdb rho Hmodel).
  apply resolve_sound.
  - apply forallb_forall with (x := left) in Hdb; assumption.
  - apply forallb_forall with (x := right) in Hdb; assumption.
Qed.

Theorem valid_trail_add db t c :
  valid_trail db t -> valid_trail (c :: db) t.
Proof.
  intro Hvalid. induction Hvalid.
  - constructor.
  - now apply valid_decision.
  - apply valid_implied; auto. now right.
Qed.

Theorem learned_conflict_excludes_original original db t c rho :
  sound_database original db ->
  scan t db = FoundConflict c ->
  extends rho (assigned t) ->
  eval_cnf rho original <> true.
Proof.
  intros Hdb Hconflict Hext Hmodel.
  apply (scan_conflict_no_model db t c rho Hconflict Hext).
  now apply Hdb.
Qed.

Theorem learned_reason_forces_original original db t c l rho :
  sound_database original db ->
  scan t db = FoundUnit c l ->
  extends rho (assigned t) ->
  eval_cnf rho original = true ->
  eval_literal rho l = true.
Proof.
  intros Hdb Hunit Hext Hmodel.
  apply scan_unit in Hunit as [Hin [Hforce _]].
  exact (implied_in_every_model db t c l rho Hin Hforce Hext
           (Hdb rho Hmodel)).
Qed.
