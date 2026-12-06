# Local macOS Verification

## Verification environment

- **Performed by:** Cherine Fons
- **Date:** December 6, 2026
- **Operating system:** macOS
- **Architecture:** Apple Silicon (ARM64)
- **Lean version:** 4.36.0
- **Lake version:** 5.0.0-src+611c117
- **Verified source commit:** `06b424b979089c4514169e9df32a3048a2467c00`

## Verification results

| Verification criterion | Result |
| --- | --- |
| Integrated proof build | Passed |
| Proof modules verified | 218 |
| Public theorems audited | 2,277 |
| Forbidden proof tokens detected | 0 |
| Strict module verification | Passed |
| Theorem signature audit | Passed |
| Axiom audit | Passed |
| Executable regression checks | Passed |
| All verification commands | Successful |
| Source integrity check | Passed |

## Reproduction procedure

The repository was cloned onto a local Apple Silicon Mac.
The pinned Lean compiler was installed through Elan,
and the complete verification pipeline was executed using:

```bash
elan toolchain install "$(cat lean-toolchain)"
lake env lean --version
bash scripts/verify.sh
```

The principal theorem,
`Paper2.MatchingSeed.counted_density_solver_certificate`,
was subsequently inspected using `#check`, `#print`,
and `#print axioms`.

The reported axiom dependencies were:

- `propext`
- `Classical.choice`
- `Quot.sound`

All nine matching initialization regression checks
also passed when executed separately.

## Verification evidence

The accompanying [verification receipt](receipt.json)
is the original machine-generated record of the
successful local execution. It records command exit
codes, source hashes, log hashes and execution timestamps.

The tracked repository files remained unchanged
following verification.

## Scope and reproducibility

This local execution reproduces the primary project's
successful Linux-based GitHub Actions verification
in a separate macOS environment.

The verification covers the primary formalization,
including the registered correctness and complexity
results. The separate mathematical companion project
is outside the scope of this repository.
