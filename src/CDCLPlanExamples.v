From Coq Require Import Lists.List.
From CoqSat Require Import Literal CNF CDCLTrail CDCLPropagate CDCLLearn
  CDCLBackjump CDCLBackjumpExamples CDCLAnalyze CDCLAnalyzeExamples CDCLPlan.
Import ListNotations.

Example duplicate_normalizes :
  normalize [Neg 0; Neg 0] = [Neg 0].
Proof. reflexivity. Qed.

Example concrete_assertion :
  plan conflict_trail conflict_db = Assert [Neg 0] 0 (Neg 0).
Proof. reflexivity. Qed.

Example duplicate_assertion :
  plan duplicate_trail duplicate_db = Assert [Neg 0] 0 (Neg 0).
Proof. reflexivity. Qed.

Example duplicate_plan_propagates :
  valid_trail ([Neg 0] :: duplicate_db)
    (imply (backjump 0 duplicate_trail) [Neg 0] (Neg 0)).
Proof.
  pose proof (plan_assert_sound
    duplicate_db duplicate_db duplicate_trail [Neg 0] 0 (Neg 0)
    (initial_database_sound duplicate_db)
    duplicate_trail_valid duplicate_assertion)
    as [_ [_ [Hvalid _]]].
  exact Hvalid.
Qed.

Example find_nonchronological_target :
  find_asserting example_trail [Pos 1; Pos 2] (level example_trail) =
  Some (1, Pos 2).
Proof. reflexivity. Qed.

Example root_conflict_is_unsat :
  plan [] [[]] = RootUnsat.
Proof. reflexivity. Qed.

Example root_conflict_justified : ~ satisfiable [[]].
Proof.
  apply (plan_root_unsat [[]] [[]] []);
    [apply initial_database_sound | constructor | exact root_conflict_is_unsat].
Qed.

Example empty_database_no_conflict :
  plan [] [] = NoConflict.
Proof. reflexivity. Qed.
