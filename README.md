# Modified set-pair density under compact multiplicities

[![Lean verification](https://github.com/Cherine-Fons/compact-density-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Cherine-Fons/compact-density-lean/actions/workflows/verify.yml)
[![Companion verification](https://github.com/Cherine-Fons/compact-density-lean/actions/workflows/verify-companion.yml/badge.svg?branch=main)](https://github.com/Cherine-Fons/compact-density-lean/actions/workflows/verify-companion.yml)

This Lean 4 project formalizes the compact-input algorithm for modified set-pair density. For an active instance, `Paper2.MatchingSeed.counted_density_solver_certificate` proves that the solver's returned fraction equals the global optimum. The same theorem certifies the output, bounds the bit lengths of the returned fraction and witness, and bounds the number of charged operations in terms of the number of vertices and support edges.

## Proof entry points

| Question | Source | Main declaration in `Paper2.MatchingSeed` |
| --- | --- | --- |
| What does the density solver return, and what does it cost? | [MatchingDensitySolver.lean](Paper2/MatchingDensitySolver.lean) | `counted_density_solver_certificate` |
| What value does the index solver compute on an active input? | [MatchingIndexSolver.lean](Paper2/MatchingIndexSolver.lean) | `active_index_formula` |
| What value does it compute after removing isolates and clipping capacities? | [MatchingIndexSolver.lean](Paper2/MatchingIndexSolver.lean) | `general_index_value` |
| What hypothesis connects that value to the fractional coloring optimum? | [MatchingIndexSolver.lean](Paper2/MatchingIndexSolver.lean) | `general_index_of_matching_polytope` |

The last theorem assumes matching-polytope sufficiency for each possible prepared instance. The [mathematical companion](companion/README.md) discharges this hypothesis and establishes the connection to the real fractional coloring optimum. The per-branch operation bound uses the positive factor `max 1 r`, where `r` counts the branch descriptors. An empty branch still incurs the cost of constructing and inspecting its descriptor list. [EmptyDescriptorCharge.lean](Paper2/EmptyDescriptorCharge.lean)

## Tools and methods

The project pins Lean 4.36.0 and uses its bundled Lake build tool. The verification script requires Bash and Python 3.9 or newer. With `elan` on your path, run these commands from the repository root.

```sh
elan toolchain install "$(cat lean-toolchain)"
lake env lean --version
bash scripts/verify.sh
```

The script inventories the public theorem declarations, rebuilds the library, checks each proof module with warnings treated as errors, audits theorem signatures and axioms, and runs the regression checks. It accepts only `propext`, `Classical.choice`, and `Quot.sound` in the reported axiom dependencies. After a successful run, `evidence/release14/receipt.json` contains the command exit codes, source digests and log digests. For version 0.14.0, the expected counts are 218 proof modules and 2,277 public theorems.


### Research provenance and acknowledgments

This repository accompanies the author's original mathematical research on strongly polynomial algorithms for modified set-pair density under compact multiplicities.

The formalization was developed under the author's direction, including the establishment of its mathematical scope, specification of verification objectives, determination of the required correspondence between the manuscript and its formal representation, review of verification findings, and resolution of mathematical and implementation issues.

Generative AI tools, including ChatGPT, assisted in translating the mathematical development into Lean, constructing and refining formal proofs, developing verification infrastructure, and preparing technical documentation.

The author independently reproduced the complete primary and companion verification pipelines on Apple Silicon macOS, inspected principal theorem statements and their logical dependencies, and executed regression checks to assess implementation behavior. Both projects were also successfully reproduced through automated Linux verification.

Formal proof checking is performed by Lean using pinned compiler and library versions. Verification receipts, theorem inventories, axiom audits, and regression results are retained as reproducible evidence within the documented scope of the formalization.

The author retains responsibility for the mathematical claims, the fidelity of their formal representation, and the interpretation of the verification results.

Third-party mathematical foundations and software dependencies are documented separately with their corresponding provenance, attribution, and licensing information.

## Cross-platform reproducibility

The primary formal verification has been reproduced
successfully on Linux and Apple Silicon macOS.

| Environment | Lean version | Proof modules | Public theorems | Status |
| --- | --- | --- | --- | --- |
| GitHub Actions (Linux) | 4.36.0 | 218 | 2,277 | Passed |
| Local macOS (ARM64) | 4.36.0 | 218 | 2,277 | Passed |

- [GitHub Actions verification](https://github.com/Cherine-Fons/compact-density-lean/actions)
- [Local macOS verification report](verification/macos/2026-12-06/README.md)
- [Original macOS verification receipt](verification/macos/2026-12-06/receipt.json)

## Complete mathematical verification

The mathematical development consists of two separately
pinned Lean projects.

| Component | Lean | Project modules | Public project theorems |
| --- | --- | --- | --- |
| Primary algorithm | 4.36.0 | 218 | 2,277 |
| Mathematical companion | 4.34.1 | 81 | 803 |
| Combined | | 299 | 3,080 |

Both components have been successfully reproduced locally
on Apple Silicon macOS.

The companion establishes the fractional coloring
optimality connection, the compact matching-polytope
characterization, and additional Appendix B results.

The compatibility library is not counted twice.
Eight adapted upstream foundation modules and their
95 public theorems are counted separately.

- [Mathematical companion](companion/README.md)
- [Companion verification report](verification/macos/2026-12-06/companion-report.md)
- [Companion verification receipt](verification/macos/2026-12-06/companion-receipt.json)
- [Upstream attribution and provenance](companion/foundation09/UPSTREAM_PROVENANCE.md)
