# Lean 4.34.1 compatibility library

The companion imports this copy of the primary algorithms. It contains the same 218 project modules: 216 byte-identical to the primary project and two proof-only adaptations for Lean 4.34.1 (`AggregationSortCost.lean` and `WYZProgress.lean`). See [the exact diff](../provenance/compatibility_proof_only.diff). No executable definition or theorem statement is changed by that diff. The compatibility library is built with the companion's pinned compiler, never by importing Lean 4.36.0 binary artifacts.
