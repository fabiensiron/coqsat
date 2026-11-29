From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF CDCLTrail CDCLPropagate.
Import ListNotations.

Definition sample_db : cnf := [[Pos 0; Pos 1]; [Neg 1]].

Example initial_scan : scan [] sample_db = FoundUnit [Neg 1] (Neg 1).
Proof. reflexivity. Qed.

Example propagated_level :
  level (imply [] [Neg 1] (Neg 1)) = 0.
Proof. reflexivity. Qed.

Example justified_trail :
  valid_trail sample_db (imply [] [Neg 1] (Neg 1)).
Proof.
  apply scan_unit_valid with (c := [Neg 1]).
  - constructor.
  - reflexivity.
Qed.

Example next_unit :
  scan (imply [] [Neg 1] (Neg 1)) sample_db =
  FoundUnit [Pos 0; Pos 1] (Pos 0).
Proof. reflexivity. Qed.

Example conflict_after_decision :
  scan (decide [] (Neg 0)) [[Pos 0]] = FoundConflict [Pos 0].
Proof. reflexivity. Qed.

Example tautology_not_a_unit :
  scan [] [[Pos 0; Neg 0]] = NoEvent.
Proof. reflexivity. Qed.

Example duplicate_is_not_singleton :
  scan [] [[Pos 0; Pos 0]] = NoEvent.
Proof. reflexivity. Qed.

Example empty_clause_conflict :
  scan [] [[]] = FoundConflict [].
Proof. reflexivity. Qed.
