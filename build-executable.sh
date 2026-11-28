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

output=${1:-"$root/coqsat"}
case $output in /*) ;; *) output="$PWD/$output";; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/coqsat-extract.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/src"
for module in Literal CNF Assignment Restrict DPLL Extract; do
    cp "$root/src/$module.v" "$work/src/"
done
cd "$work"
for module in Literal CNF Assignment Restrict DPLL Extract; do
    compile -q -native-compiler no -R "$work/src" CoqSat "$work/src/$module.v"
done
cp "$root/ocaml/main.ml" main.ml
ocamlopt -o "$output" solver.mli solver.ml main.ml
echo "Built $output"
