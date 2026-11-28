From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From CoqSat Require Import DPLL Assignment.

Extraction Language OCaml.
Extraction "solver.ml" DPLL.solve Assignment.complete.
