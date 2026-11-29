From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From CoqSat Require Import CDCL Assignment.

Extraction Language OCaml.
Extraction "cdcl_solver.ml" CDCL.solve Assignment.complete.
