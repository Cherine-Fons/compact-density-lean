# Mathematical companion

This project supplies the mathematical foundations that connect the compact-density algorithm to fractional edge-coloring optimality, together with the compact matching-polytope characterization and the additional Appendix B algorithms and results.

## Proof entry points

- [`MatchingSeedIndexCertificate.lean`](foundation09/Paper2Math/MatchingSeedIndexCertificate.lean): `matching_seed_general_index_is_real_optimum`, `matching_seed_general_index_is_canonical_optimum`, `matching_seed_general_index_is_exact_cover_optimum`, and `matching_seed_general_index_is_rational_optimum`.
- [`CompactPolytopeDescription.lean`](foundation09/Paper2Math/CompactPolytopeDescription.lean): `compact_hull_iff_box_degree_odd_blossoms` for every real compact vector.
- [`BlossomNewtonCertificate.lean`](foundation09/Paper2Math/BlossomNewtonCertificate.lean): the Appendix B residual-iteration certificate and associated numerical and cost results.

## Tools and methods

The primary project uses Lean 4.36.0. This project uses Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`), Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`, and eight adapted upstream perfect-matching modules. The dependency revisions and archive checksums are in [the dependency manifest](foundation09/evidence/dependency_source_manifest.json). The official Mathlib cache supplies the external library; the project and adapted upstream proof sources are compiled from source. See [upstream provenance and license](foundation09/UPSTREAM_PROVENANCE.md) and [Apache 2.0 license](foundation09/LICENSE-UPSTREAM). Third-party licensing applies to its respective sources; it does not grant a license to the entire repository.

The companion rebuilds the primary compatibility library under its own Lean version; the 218 compatibility modules are not counted again as new mathematical modules. The mathematical statements and executable algorithms are unchanged by the two recorded proof-only compatibility adaptations.

### Reproduction

From the repository root on Linux x86-64 (Python 3.12 or newer, tar and zstd available) or Apple Silicon macOS (Python 3.12 or newer and Elan available):

```sh
cd companion/foundation09
python3 scripts/bootstrap_pinned.py
python3 scripts/verify_foundation.py
```

The Linux bootstrap checks the pinned compiler archive SHA-256. On macOS the compiler is installed through Elan and its version and commit are checked; the Linux archive digest is not a Mac binary digest. Both routes check every pinned dependency archive SHA-256. The runner compiles 81 project modules and eight adapted upstream modules, checks their public signatures and axiom dependencies, and checks the order-regression theorems. The expected receipt records 95 successful commands, 81 project modules, 803 public project theorems, eight upstream modules and 898 total inventoried public theorems. A successful run generates `foundation09/evidence/release14/receipt.json` and log files. Generated files and dependency caches are excluded from version control.

### Verification record and limitations

The original Checkpoint 14 Linux verification passed on December 5, 2026. Its unchanged [receipt](provenance/checkpoint14/companion_receipt.json) and [theorem inventory](provenance/checkpoint14/theorem_inventory.json) are retained as historical evidence, not as a receipt for the present source package. Three third-party source files now have modification-notice comments, and build scripts have been extended to resolve the correct compiler on macOS; the original versions and exact proof-only compatibility diff are retained for comparison. Fresh Linux and macOS execution of this distribution must be recorded separately.

The combined primary and companion projects contain 299 distinct project proof modules and 3,080 public project theorems, excluding eight upstream modules and their 95 theorems. Counts refer to the recorded proof inventory. The certified cost model counts arithmetic and comparison operations, not native execution time; the index algorithm returns its value and lower-bound witness, not a constructed fractional coloring. No claim is made that Lean checks the manuscript PDF directly or that every Mathlib theorem has been independently rebuilt.
