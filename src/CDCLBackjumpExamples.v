From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF CDCLTrail CDCLPropagate
  CDCLLearn CDCLLearnExamples CDCLBackjump.
Import ListNotations.

(* An illustrative valid trail: the CDCL loop is not implemented yet,
   so this example does not claim these decisions arose from propagation. *)
Definition example_trail : trail :=
  decide (decide (decide [] (Neg 1)) (Neg 2)) (Pos 3).

Example example_trail_valid : valid_trail premise_db example_trail.
Proof.
  unfold example_trail.
  apply valid_decision.
  - apply valid_decision.
    + apply valid_decision.
      * constructor.
      * intros k Hin. inversion Hin.
    + intros k [Heq | []]. subst k. discriminate.
  - intros k [Heq | [Heq | []]]; subst k; discriminate.
Qed.

Example skip_two_levels :
  backjump 1 example_trail = decide [] (Neg 1).
Proof. reflexivity. Qed.

Example learned_clause_asserts :
  scan (backjump 1 example_trail) ([Pos 1; Pos 2] :: premise_db) =
  FoundUnit [Pos 1; Pos 2] (Pos 2).
Proof. reflexivity. Qed.

Example learned_backjump_correct :
  sound_database premise_db ([Pos 1; Pos 2] :: premise_db) /\
  valid_trail ([Pos 1; Pos 2] :: premise_db)
    (imply (backjump 1 example_trail) [Pos 1; Pos 2] (Pos 2)).
Proof.
  pose proof (assert_after_backjump
    premise_db premise_db example_trail 1 [Pos 1; Pos 2] (Pos 2)
    (initial_database_sound premise_db)
    (derivable_entailed premise_db [Pos 1; Pos 2] resolvent_derivable)
    example_trail_valid learned_clause_asserts) as [Hdb [Htrail _]].
  now split.
Qed.
