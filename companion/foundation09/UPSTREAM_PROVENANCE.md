# Perfect-matching polytope foundation

This isolated Lean 4.34.1 capsule reuses eight source modules from
OpenAI's public mathematics repository, revision
`3344da59991ed94f9ba711217b29c1d760badfa6`.

Primary source:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Polytope.lean

The source is covered by the upstream Apache 2.0 license, reproduced in
`LICENSE-UPSTREAM`. All eight original module bytes are retained under `vendor/OAI`. In the compiled
copy, three umbrella `import Mathlib` lines are replaced by specific Mathlib
imports. Every theorem statement and proof body is unchanged. The three adapted files carry explicit modification notices. `evidence/narrow_imports.patch` and `evidence/upstream_adaptation_receipt.json` describe the original import-only adaptation; the historical adapted bytes are retained under `../provenance/checkpoint14/original_adapted/`. Their source
hashes, dependency revisions, source archive hashes, compiler version, build
commands and exit codes are retained in `evidence/`.

The theorem states that, for a finite loopless multigraph with an even number
of vertices, the convex hull of indicators of actual perfect matchings equals
the system of nonnegative edge coordinates, degree equalities one, and odd-cut
inequalities of mass at least one. Distinct edge labels retain parallel copies.
It does not itself assert a capacitated f-matching polytope characterization.

The proof uses Mathlib's Tutte theorem, induction on vertex cardinality,
contraction and coupling at tight odd cuts, and an extreme-point perturbation
argument. The final theorem's logical axioms and its type are checked explicitly;
source inspection alone is not counted as verification.

## Version and dependency boundary

The original source revision pins Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The Paper2 Std source is compiled in a separate compatibility build before import into this project. Of the 218 primary modules, 216 are byte-identical and two contain only proof-level toolchain compatibility adaptations; see `../provenance/compatibility_proof_only.diff`. Its original Lean 4.36.0 verification remains separate.
There is no cross-version import of binary `.olean` files.

This capsule deliberately does not execute the upstream repository's large
Lake configuration. It uses a minimal local-path configuration containing only
Mathlib's pinned dependency closure and the unchanged Paper2 compatibility source.
Mathlib's content-addressed official cache is retrieved under the original
Mathlib manifest. Cache dependency artifacts are relocated beside their identical
pinned source packages. The eight reused proof modules are compiled from source.

Use direct `scripts/lean_direct.py` compilation for this capsule's modules, as invoked by `scripts/verify_foundation.py`. Local-path dependencies make upstream Lake build
trace metadata unsuitable for deciding cache freshness; this affects rebuild
scheduling, not Lean theorem types or kernel checking.

## Verified result

In the original Checkpoint 14 run, all eight modules passed strict compilation (`autoImplicit=false`,
`warningAsError=true`). Both `polytope_eq_constraints` and
`mem_polytope_iff` were audited; their only logical axioms are `propext`,
`Classical.choice`, and `Quot.sound`. The current verification gate regenerates the theorem signature and axiom reports in `evidence/release14/`. No matching-polytope hypothesis appears
in the final perfect-matching theorem.
