import Paper2.OracleBranchSelectionCost
import Paper2.OracleAtomEnumerationCost

/-!
The fully instantiated residual oracle with a support-only operation bound.
The instrumented result equals the concrete parity/Edmonds--Karp oracle,
including deterministic tie handling. Every returned shore carries the cost
of its two contraction lookups; no unit-cost lookup assumption is introduced.

The counter is for the stated arithmetic/comparison RAM model, not Lean's
host runtime or bit operations. Descriptor generation, scalar scans, terminal
construction, topology construction, reindexing, parity tests, minimum-cut
calls, shore recovery and final integer residual comparisons all contribute.
-/

namespace Paper2
namespace OracleRAM

def branchResidualCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) : Option (CountedShore n) × Nat :=
  let atoms := branchAtomsCounted G j
  let answer := selectBranchAtomsCounted G j A B atoms.1
  (answer.1,atoms.2+answer.2+4)

theorem branch_residual_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) :
    (branchResidualCounted G j A B).1.map shoreValue =
      executableBranchResidual G j A B := by
  simp only [branchResidualCounted, branch_atoms_counted_value]
  exact select_branch_atoms_counted_value G j A B

def residualOracleBudget (n m : Nat) : Nat :=
  atomEnumerationBudget n m+branchSelectionBudget n m+4

theorem branch_residual_counted_charge {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) :
    (branchResidualCounted G j A B).2 ≤ residualOracleBudget n G.support.length := by
  have he := branch_atoms_counted_bound G j
  have hs := select_branch_atoms_counted_charge G j A B
  simp only [branchResidualCounted, branch_atoms_counted_value, residualOracleBudget]
  omega

theorem branch_residual_counted_lookup {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (U : CountedShore n)
    (hU : (branchResidualCounted G j A B).1 = some U) :
    ∀ v, (U v).2 ≤ 100*(n+4) := by
  simp only [branchResidualCounted, branch_atoms_counted_value] at hU
  exact select_branch_atoms_counted_lookup G j A B U hU

end OracleRAM
end Paper2
