#!/bin/sh
set -eu

if command -v coqc >/dev/null 2>&1; then
    compile() { coqc "$@"; }
    check() { coqchk "$@"; }
elif command -v rocq >/dev/null 2>&1; then
    compile() { rocq compile "$@"; }
    check() { rocq check "$@"; }
else
    echo "Activate your Coq 8.20.1 or Rocq 9 environment first." >&2
    exit 1
fi

compile --version
root=$(CDPATH= cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/coqsat.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# Start from sources: .vo files from a different compiler cannot be reused.
mkdir "$work/src"
work=$(CDPATH= cd "$work" && pwd)
cd "$work" # Keep tactic caches beside the temporary build products.
for module in Literal CNF Assignment Restrict DPLL DPLLProof Examples Extract \
              CDCLTrail CDCLPropagate CDCLExamples CDCLLearn CDCLLearnExamples \
              CDCLBackjump CDCLBackjumpExamples CDCLAnalyze CDCLAnalyzeExamples \
              CDCLPlan CDCLPlanExamples CDCLStep CDCLStepExamples \
              CDCLDecision CDCLCycle CDCLCycleExamples CDCLProgress CDCLBound \
              CDCLSearchProof CDCL CDCLSolverExamples ExtractCDCL; do
    cp "$root/src/$module.v" "$work/src/"
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/src/$module.v"
done
check -silent -R "$work/src" CoqSat CoqSat.DPLLProof CoqSat.Examples CoqSat.Extract \
  CoqSat.CDCLPropagate CoqSat.CDCLExamples CoqSat.CDCLLearnExamples \
  CoqSat.CDCLBackjumpExamples CoqSat.CDCLAnalyzeExamples CoqSat.CDCLPlanExamples \
  CoqSat.CDCLStepExamples CoqSat.CDCLCycleExamples CoqSat.CDCLSolverExamples \
  CoqSat.ExtractCDCL

# Kernel checking permits axioms. Check the public proof dependencies as well.
for theorem in eval_complement consistent_add_fresh complete_extends \
               eval_restrict restrict_occurs restrict_variable_absent restrict_count_lt \
               search_correct solve_sat_sound solve_model_correct solve_unsat_sound solve_complete; do
    cat > "$work/Audit.v" <<EOF
From CoqSat Require Import Literal Assignment Restrict DPLLProof.
Print Assumptions $theorem.
EOF
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/Audit.v" > "$work/report"
    echo "$theorem:"
    cat "$work/report"
    grep -Fxq 'Closed under the global context' "$work/report" || exit 1
done
for theorem in valid_trail_consistent reason_forces implied_in_every_model \
               conflict_excludes_model inspect_conflict inspect_unit inspect_unit_fresh \
               scan_conflict scan_unit scan_unit_valid scan_conflict_no_model; do
    cat > "$work/Audit.v" <<EOF
From CoqSat Require Import CDCLTrail CDCLPropagate.
Print Assumptions $theorem.
EOF
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/Audit.v" > "$work/report"
    echo "$theorem:"
    cat "$work/report"
    grep -Fxq 'Closed under the global context' "$work/report" || exit 1
done
for theorem in resolve_sound derivable_entailed derive_empty_unsat \
               initial_database_sound add_entailed add_derived \
               resolve_database_sound valid_trail_add \
               learned_conflict_excludes_original learned_reason_forces_original; do
    cat > "$work/Audit.v" <<EOF
From CoqSat Require Import CDCLLearn.
Print Assumptions $theorem.
EOF
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/Audit.v" > "$work/report"
    echo "$theorem:"
    cat "$work/report"
    grep -Fxq 'Closed under the global context' "$work/report" || exit 1
done
for theorem in backjump_valid backjump_level backjump_strict backjump_stable \
               backjump_assigned_incl backjump_extends assert_after_backjump; do
    cat > "$work/Audit.v" <<EOF
From CoqSat Require Import CDCLBackjump.
Print Assumptions $theorem.
EOF
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/Audit.v" > "$work/report"
    echo "$theorem:"
    cat "$work/report"
    grep -Fxq 'Closed under the global context' "$work/report" || exit 1
done
for theorem in analyze_entailed resolve_remains_falsified \
               analyze_falsified_full analyze_conflict analyze_scan_sound \
               add_analyzed_clause; do
    cat > "$work/Audit.v" <<EOF
From CoqSat Require Import CDCLAnalyze.
Print Assumptions $theorem.
EOF
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/Audit.v" > "$work/report"
    echo "$theorem:"
    cat "$work/report"
    grep -Fxq 'Closed under the global context' "$work/report" || exit 1
done
for theorem in normalize_eval normalize_entailed normalize_falsified \
               find_asserting_sound plan_clause_facts plan_root_unsat \
               plan_assert_sound plan_unresolved_sound; do
    cat > "$work/Audit.v" <<EOF
From CoqSat Require Import CDCLPlan.
Print Assumptions $theorem.
EOF
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/Audit.v" > "$work/report"
    echo "$theorem:"
    cat "$work/report"
    grep -Fxq 'Closed under the global context' "$work/report" || exit 1
done
for theorem in advance_progress advance_unsat_sound advance_await \
               conflict_has_plan advance_no_mismatch advance_unresolved_sound; do
    cat > "$work/Audit.v" <<EOF
From CoqSat Require Import CDCLStep.
Print Assumptions $theorem.
EOF
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/Audit.v" > "$work/report"
    echo "$theorem:"
    cat "$work/report"
    grep -Fxq 'Closed under the global context' "$work/report" || exit 1
done
for theorem in free_variable_fresh pick_clause_sound pick_formula_sound \
               select_sat_sound select_decision_sound \
               cycle_moved cycle_sat_sound cycle_sat_satisfiable \
               cycle_unsat_sound cycle_no_mismatch; do
    cat > "$work/Audit.v" <<EOF
From CoqSat Require Import CDCLDecision CDCLCycle.
Print Assumptions $theorem.
EOF
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/Audit.v" > "$work/report"
    echo "$theorem:"
    cat "$work/report"
    grep -Fxq 'Closed under the global context' "$work/report" || exit 1
done
for theorem in analyze_decision_cut decision_cut_asserts conflict_plan_total \
               conflict_learned_new measure_learn cycle_not_blocked_decision \
               cycle_not_blocked_conflict cycle_decreases CDCL.solve_correct \
               CDCL.solve_sat_sound CDCL.solve_model_correct \
               CDCL.solve_unsat_sound CDCL.solve_complete; do
    cat > "$work/Audit.v" <<EOF
From CoqSat Require Import CDCLProgress CDCLBound CDCLSearchProof CDCL.
Print Assumptions $theorem.
EOF
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/Audit.v" > "$work/report"
    echo "$theorem:"
    cat "$work/report"
    grep -Fxq 'Closed under the global context' "$work/report" || exit 1
done
echo "Core checks passed."
