import Paper2.OracleBranchCost

/-! One explicit polynomial majorant for every charged residual-oracle operation.
This preserves the manuscript's family-count times cubic-vertex and quadratic-
record dependence, including all construction and selection work. -/

namespace Paper2
namespace OracleRAM

theorem residual_oracle_budget_polynomial (n m : Nat) :
    residualOracleBudget n m ≤
      100000 * atomicFamilyCarrier n m * (n+4)^3 * (m+n+4)^2 := by
  unfold residualOracleBudget atomEnumerationBudget branchSelectionBudget
    atomicTotalBudget atomicConstructionBudget routedConstructionBudget
    terminalConstructionBudget parityTotalBudget ordinaryTotalBudget ordinaryFlowBudget
    ordinaryQueryBudget terminalQueryBudget scalarBudget atomicFamilyCarrier
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  grind

theorem branch_residual_operations_polynomial {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    (branchResidualCounted G j A B).2 ≤
      100000 * atomicFamilyCarrier n G.support.length *
        (n+4)^3 * (G.support.length+n+4)^2 :=
  Nat.le_trans (branch_residual_counted_charge G j A B)
    (residual_oracle_budget_polynomial n G.support.length)

theorem twice_binomial_two (n : Nat) : 2*binomial n 2+n = n*n := by
  induction n with
  | zero => simp [binomial]
  | succ n ih =>
    rw [binomial,binomial_one]
    grind

theorem cube_le_binomial_three_carrier (n : Nat) :
    n*n*n ≤ 27*(binomial n 3+n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htwo := twice_binomial_two n
    have hstep : 3*n*n+3*n+1 ≤ 27*binomial n 2+27 := by
      by_cases hn : 2 ≤ n
      · have hnn := Nat.mul_le_mul_left n hn
        grind
      · have hncase : n = 0 ∨ n = 1 := by omega
        rcases hncase with rfl | rfl <;> decide
    rw [binomial]
    grind

/-- The manuscript's family carrier before the coarser cubic replacement. -/
def exactAtomicFamilyCarrier (n m : Nat) : Nat :=
  1+2*m*n+n+binomial n 3+2*m

theorem atomic_family_carrier_le_exact (n m : Nat) :
    atomicFamilyCarrier n m ≤ 28*exactAtomicFamilyCarrier n m := by
  have hc := cube_le_binomial_three_carrier n
  unfold atomicFamilyCarrier exactAtomicFamilyCarrier
  grind

theorem residual_oracle_budget_exact_family (n m : Nat) :
    residualOracleBudget n m ≤
      2800000 * exactAtomicFamilyCarrier n m * (n+4)^3 * (m+n+4)^2 := by
  have h := residual_oracle_budget_polynomial n m
  have hc := Nat.mul_le_mul_right ((n+4)^3*(m+n+4)^2)
    (Nat.mul_le_mul_left 100000 (atomic_family_carrier_le_exact n m))
  grind

theorem branch_residual_operations_exact_family {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    (branchResidualCounted G j A B).2 ≤
      2800000 * exactAtomicFamilyCarrier n G.support.length *
        (n+4)^3 * (G.support.length+n+4)^2 :=
  Nat.le_trans (branch_residual_counted_charge G j A B)
    (residual_oracle_budget_exact_family n G.support.length)

end OracleRAM
end Paper2
