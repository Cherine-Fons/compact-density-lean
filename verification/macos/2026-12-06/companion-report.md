# Mathematical Companion — Local macOS Verification

## Verification environment

- **Performed by:** Cherine Fons
- **Date:** December 6, 2026
- **Platform:** Apple Silicon macOS (ARM64)
- **Lean:** 4.34.1
- **Compiler commit:** `5045d0056413266e57c625dcd7c365b10e377c52`
- **Mathlib revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Verification release:** 0.14.0

## Results

| Verification criterion | Result |
| --- | --- |
| Companion project modules | 81 |
| Public project theorems | 803 |
| Adapted upstream modules | 8 |
| Public upstream theorems | 95 |
| Total public theorems audited | 898 |
| Verification commands | 95 successful |
| Compatibility library build | Passed |
| Dependency archive integrity | Passed |
| Theorem signature audit | Passed |
| Axiom audit | Passed |
| Order-regression checks | Passed |
| Source integrity | Passed |

## Reproduction

From the repository root:

```sh
cd companion/foundation09
python3 scripts/bootstrap_pinned.py
python3 scripts/verify_foundation.py
```

The pinned dependencies were restored and verified,
the compatibility library was built, and all companion
and adapted upstream proof modules were compiled.

## Principal mathematical results

The following declarations were inspected directly
using `#check` and `#print axioms`:

- `Paper2Math.matching_seed_general_index_is_real_optimum`
- `Paper2Math.Radial.compact_hull_iff_box_degree_odd_blossoms`

The first establishes that the general index solver
returns the real fractional coloring optimum.

The second establishes the compact matching-polytope
characterization through box, degree and odd-blossom
inequalities for arbitrary real compact vectors.

Both declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`.

## Evidence and attribution

The original local execution record is preserved in
[companion-receipt.json](companion-receipt.json).

Dependency information, upstream attribution and
verification methods are documented in the
[mathematical companion](../../../companion/README.md).

Together with the primary verification, this establishes
local reproducibility of 299 distinct project proof
modules and 3,080 public project theorems. The compatibility
copies and upstream foundations are counted separately.
