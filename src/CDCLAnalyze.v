From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF Assignment CDCLTrail CDCLPropagate CDCLLearn.
Import ListNotations.

(* Inspect the conflicting trail from newest to oldest. An implied literal
   falsifies its complement in the current clause; resolve with its reason
   before moving to the older trail. Decisions have no reason to resolve.
   The walk is structural, not a fuel-bounded search. *)
Fixpoint analyze (t : trail) (conflict : clause) : clause :=
  match t with
  | [] => conflict
  | e :: older =>
      match source e with
      | Decision => analyze older conflict
      | Implied reason =>
          if in_dec literal_eq_dec (complement (chosen e)) conflict
          then analyze older
                 (resolve (complement (chosen e)) conflict reason)
          else analyze older conflict
      end
  end.

Definition analyze_scan (t : trail) (db : cnf) : option clause :=
  match scan t db with
  | FoundConflict c => Some (analyze t c)
  | NoEvent | FoundUnit _ _ => None
  end.

(* Each reason is a clause in the sound database. At a resolution step
   both parents are true in every model of the original CNF. *)
Theorem analyze_entailed original db t c :
  sound_database original db ->
  valid_trail db t ->
  entailed original c ->
  entailed original (analyze t c).
Proof.
  intros Hdb Htrail. revert c.
  induction Htrail as
    [| older l Hvalid IH Hfresh
     | older reason l Hvalid IH Hfresh Hin Hforce];
    intros c Hc; simpl.
  - exact Hc.
  - now apply IH.
  - destruct (in_dec literal_eq_dec (complement l) c) as [Hoccur | Habsent].
    + apply IH. intros rho Hmodel.
      apply resolve_sound.
      * exact (Hc rho Hmodel).
      * pose proof (Hdb rho Hmodel) as Hdb_model.
        apply forallb_forall with (x := reason) in Hdb_model;
          [exact Hdb_model | exact Hin].
    + now apply IH.
Qed.

(* Older entries are still present in any extension of the current trail. *)
Lemma older_assigned_incl older l :
  incl (assigned older) (assigned (decide older l)).
Proof. rewrite assigned_decide. intros k Hin. now right. Qed.

Lemma older_implied_incl older reason l :
  incl (assigned older) (assigned (imply older reason l)).
Proof. rewrite assigned_imply. intros k Hin. now right. Qed.

(* Resolution replaces the falsified pivot literal by literals of its
   reason that were already false on the older trail. *)
Lemma resolve_remains_falsified full older c reason l :
  incl (assigned (imply older reason l)) (assigned full) ->
  falsified full c ->
  forces older reason l ->
  falsified full (resolve (complement l) c reason).
Proof.
  intros Hsub Hfalse [_ Hothers] k Hk.
  unfold resolve in Hk.
  apply in_app_or in Hk as [Hleft | Hright].
  - apply in_remove in Hleft as [Hin _].
    exact (Hfalse k Hin).
  - apply in_remove in Hright as [Hin Hneq].
    rewrite complement_involutive in Hneq.
    apply Hsub. rewrite assigned_imply. right.
    exact (Hothers k Hin Hneq).
Qed.

Theorem analyze_falsified_full db t full c :
  valid_trail db t ->
  incl (assigned t) (assigned full) ->
  falsified full c ->
  falsified full (analyze t c).
Proof.
  intro Hvalid. revert full c.
  induction Hvalid as
    [| older l Hvalid IH Hfresh
     | older reason l Hvalid IH Hfresh Hin Hforce];
    intros full c Hsub Hfalse; simpl.
  - exact Hfalse.
  - apply IH with (full := full).
    + intros k Hk. apply Hsub. apply older_assigned_incl. exact Hk.
    + exact Hfalse.
  - destruct (in_dec literal_eq_dec (complement l) c) as [Hoccur | Habsent].
    + apply IH with (full := full).
      * intros k Hk. apply Hsub. apply older_implied_incl. exact Hk.
      * exact (resolve_remains_falsified full older c reason l Hsub Hfalse Hforce).
    + apply IH with (full := full).
      * intros k Hk. apply Hsub. apply older_implied_incl. exact Hk.
      * exact Hfalse.
Qed.

Theorem analyze_conflict original db t c :
  sound_database original db ->
  valid_trail db t ->
  scan t db = FoundConflict c ->
  entailed original (analyze t c) /\
  falsified t (analyze t c).
Proof.
  intros Hdb Htrail Hscan.
  apply scan_conflict in Hscan as [Hin Hfalse].
  split.
  - apply analyze_entailed with (db := db); [exact Hdb | exact Htrail |].
    intros rho Hmodel.
    pose proof (Hdb rho Hmodel) as Hdb_model.
    apply forallb_forall with (x := c) in Hdb_model;
      [exact Hdb_model | exact Hin].
  - apply analyze_falsified_full with (db := db);
      [exact Htrail | apply incl_refl | exact Hfalse].
Qed.

Theorem analyze_scan_sound original db t learned :
  sound_database original db ->
  valid_trail db t ->
  analyze_scan t db = Some learned ->
  entailed original learned /\ falsified t learned.
Proof.
  intros Hdb Htrail.
  unfold analyze_scan.
  destruct (scan t db) as [| c | c l] eqn:Hscan; try discriminate.
  intros Hresult. inversion Hresult; subst learned.
  exact (analyze_conflict original db t c Hdb Htrail Hscan).
Qed.

Corollary add_analyzed_clause original db t learned :
  sound_database original db ->
  valid_trail db t ->
  analyze_scan t db = Some learned ->
  sound_database original (learned :: db).
Proof.
  intros Hdb Htrail Hanalyzed.
  apply add_entailed; [exact Hdb |].
  exact (proj1 (analyze_scan_sound original db t learned Hdb Htrail Hanalyzed)).
Qed.
