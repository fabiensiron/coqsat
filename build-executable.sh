#!/bin/sh
set -eu

root=$(CDPATH= cd "$(dirname "$0")" && pwd)
if command -v coqc >/dev/null 2>&1; then
    compile() { coqc "$@"; }
elif command -v rocq >/dev/null 2>&1; then
    compile() { rocq compile "$@"; }
else
    echo "Activate a Coq or Rocq environment first." >&2
    exit 1
fi
command -v ocamlopt >/dev/null 2>&1 || {
    echo "ocamlopt is required." >&2
    exit 1
}

case ${1:-} in
    --cdcl)
        shift
        output=${1:-"$root/coqsat-cdcl"}
        modules="Literal CNF Assignment Restrict CDCLTrail CDCLPropagate
          CDCLLearn CDCLBackjump CDCLAnalyze CDCLPlan CDCLStep CDCLDecision
          CDCLCycle CDCLProgress CDCLBound CDCLSearchProof CDCL ExtractCDCL"
        extracted=cdcl_solver
        ;;
    *)
        output=${1:-"$root/coqsat"}
        modules="Literal CNF Assignment Restrict DPLL Extract"
        extracted=solver
        ;;
esac
case $output in /*) ;; *) output="$PWD/$output";; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/coqsat-extract.XXXXXXXX")
work=$(CDPATH= cd "$work" && pwd)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/src"
cd "$work"
for module in $modules; do
    cp "$root/src/$module.v" "$work/src/"
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/src/$module.v"
done
if [ "$extracted" != solver ]; then
    mv "$extracted.ml" solver.ml
    mv "$extracted.mli" solver.mli
fi
cp "$root/ocaml/main.ml" main.ml
ocamlopt -o "$output" solver.mli solver.ml main.ml
echo "Built $output"
