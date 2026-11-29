From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF CDCLTrail CDCLPropagate
  CDCLLearn CDCLBackjump CDCLAnalyze.
Import ListNotations.

Definition conflict_db : cnf := [[Neg 0; Pos 1]; [Neg 1]].
Definition conflict_trail : trail :=
  imply (decide [] (Pos 0)) [Neg 0; Pos 1] (Pos 1).

Example conflict_trail_valid : valid_trail conflict_db conflict_trail.
Proof.
  unfold conflict_trail.
  apply scan_unit_valid with (c := [Neg 0; Pos 1]).
  - apply valid_decision; [constructor |].
    intros k Hin. inversion Hin.
  - reflexivity.
Qed.

Example concrete_conflict :
  scan conflict_trail conflict_db = FoundConflict [Neg 1].
Proof. reflexivity. Qed.

Example concrete_analysis :
  analyze_scan conflict_trail conflict_db = Some [Neg 0].
Proof. reflexivity. Qed.

Example analyzed_clause_asserts_at_root :
  scan (backjump 0 conflict_trail) ([Neg 0] :: conflict_db) =
  FoundUnit [Neg 0] (Neg 0).
Proof. reflexivity. Qed.

Example analyzed_backjump_valid :
  valid_trail ([Neg 0] :: conflict_db)
    (imply (backjump 0 conflict_trail) [Neg 0] (Neg 0)).
Proof.
  destruct (analyze_scan_sound conflict_db conflict_db conflict_trail [Neg 0]
    (initial_database_sound conflict_db)
    conflict_trail_valid concrete_analysis) as [Hlearned _].
  destruct (assert_after_backjump
    conflict_db conflict_db conflict_trail 0 [Neg 0] (Neg 0)
    (initial_database_sound conflict_db) Hlearned
    conflict_trail_valid analyzed_clause_asserts_at_root)
    as [_ [Htrail _]].
  exact Htrail.
Qed.

(* Duplicates are semantically harmless, but the current singleton-list
   unit scanner does not regard a repeated literal as a unit. *)
Definition duplicate_db : cnf :=
  [[Neg 0; Neg 0; Pos 1]; [Neg 1]].
Definition duplicate_trail : trail :=
  imply (decide [] (Pos 0)) [Neg 0; Neg 0; Pos 1] (Pos 1).

Example duplicate_trail_valid : valid_trail duplicate_db duplicate_trail.
Proof.
  unfold duplicate_trail.
  apply scan_unit_valid with (c := [Neg 0; Neg 0; Pos 1]).
  - apply valid_decision; [constructor |].
    intros k Hin. inversion Hin.
  - reflexivity.
Qed.

Example duplicate_analysis :
  analyze_scan duplicate_trail duplicate_db = Some [Neg 0; Neg 0].
Proof. reflexivity. Qed.

Example duplicate_not_recognized_as_unit :
  inspect [] [Neg 0; Neg 0] = Open.
Proof. reflexivity. Qed.

Example root_conflict_analysis :
  analyze_scan [] [[]] = Some [].
Proof. reflexivity. Qed.
