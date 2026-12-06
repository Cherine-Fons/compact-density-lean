import Paper2.MainOperationBound

/-!
The residual-oracle charge with the individual branch family count retained.
The exact number of descriptors may be zero, whereas initializing and reporting
the empty answer still costs a positive constant. Accordingly the unconditional
bound uses max(1,r); when r is positive this is exactly the displayed r factor.
The manuscript's four positive dimensional envelopes are also instantiated.
-/

namespace Paper2
namespace OracleRAM

def branchSpecificBudget (n m r : Nat) : Nat :=
  atomEnumerationBudget n m+
    r*(atomicTotalBudget n m+2*scalarBudget n m (100*(n+4))+14)+10

theorem branch_residual_specific_charge {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    (branchResidualCounted G j A B).2 ≤
      branchSpecificBudget n G.support.length (branchAtoms G j).length := by
  have he := branch_atoms_counted_bound G j
  have hc := branch_candidates_counted_charge G j A B
  have hl := branch_candidates_counted_length G j A B (branchAtoms G j)
  have hm := minimum_counted_bound (residualCounted G j A B)
    (branchCandidatesCounted G j A B (branchAtoms G j)).1
    (scalarBudget n G.support.length (100*(n+4))+3)
    (fun U hU => residual_counted_bound G j A B U (100*(n+4))
      (branch_candidates_counted_lookup G j A B U hU))
  have hp := Nat.mul_le_mul_right (2*(scalarBudget n G.support.length (100*(n+4))+3)+4) hl
  simp only [branchResidualCounted,branch_atoms_counted_value,selectBranchAtomsCounted]
  unfold branchSpecificBudget
  simp only [Nat.mul_add] at *
  omega

theorem branch_specific_budget_polynomial (n m r : Nat) :
    branchSpecificBudget n m r ≤ 100000*(r+1)*(n+4)^3*(m+n+4)^2 := by
  unfold branchSpecificBudget atomEnumerationBudget atomicTotalBudget
    atomicConstructionBudget routedConstructionBudget terminalConstructionBudget
    parityTotalBudget ordinaryTotalBudget ordinaryFlowBudget ordinaryQueryBudget
    terminalQueryBudget scalarBudget
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  grind

/-- Any positive upper bound on this branch's descriptor count suffices; the
total family count of the other three branches does not enter the estimate. -/
theorem branch_residual_positive_family_rate {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B Rj : Nat)
    (hcount : (branchAtoms G j).length ≤ Rj) (hpos : 1 ≤ Rj) :
    (branchResidualCounted G j A B).2 ≤
      14400000*Rj*(n+3)^3*(G.support.length+n)^2 := by
  have hc := branch_residual_specific_charge G j A B
  have hp := branch_specific_budget_polynomial n G.support.length (branchAtoms G j).length
  have hr : (branchAtoms G j).length+1 ≤ 2*Rj := by omega
  have hdim := DensityRAM.compact_support_dimension_lower_bounds G
  have hf := DensityRAM.shifted_graph_factors_le_manuscript n G.support.length hdim.1 hdim.2.1
  have ha := Nat.mul_le_mul (Nat.mul_le_mul_left 100000 hr) hf
  grind

theorem branch_residual_exact_family_rate {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (hpos : 0 < (branchAtoms G j).length) :
    (branchResidualCounted G j A B).2 ≤
      14400000*(branchAtoms G j).length*(n+3)^3*(G.support.length+n)^2 :=
  branch_residual_positive_family_rate G j A B _ (Nat.le_refl _) hpos

theorem branch_residual_zero_safe_family_rate {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    (branchResidualCounted G j A B).2 ≤
      14400000*max 1 (branchAtoms G j).length*(n+3)^3*(G.support.length+n)^2 :=
  branch_residual_positive_family_rate G j A B _ (Nat.le_max_right _ _) (Nat.le_max_left _ _)

/-- These are the four support-dimensional family envelopes displayed in the
manuscript. They remain positive for every valid compact input. -/
def branchFamilyCarrier (n m : Nat) : DensityBranch → Nat
  | .low0 => 1
  | .low1 => 2*m*n
  | .high0 => n+binomial n 3
  | .high1 => 2*m

theorem branch_family_carrier_bounds {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    (branchAtoms G j).length ≤ branchFamilyCarrier n G.support.length j ∧
      1 ≤ branchFamilyCarrier n G.support.length j := by
  have hd := DensityRAM.compact_support_dimension_lower_bounds G
  cases j with
  | low0 =>
    refine ⟨?_,Nat.le_refl _⟩
    rw [low0_atomic_count]
    exact Nat.le_refl _
  | low1 =>
    refine ⟨low1_atomic_count_le G,?_⟩
    change 1 ≤ 2*G.support.length*n
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  | high0 =>
    refine ⟨high0_atomic_count_le G,?_⟩
    change 1 ≤ n+binomial n 3
    omega
  | high1 =>
    refine ⟨?_,?_⟩
    · rw [high1_atomic_count]
      exact Nat.le_refl _
    · change 1 ≤ 2*G.support.length
      omega

theorem branch_residual_dimensional_family_rate {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    (branchResidualCounted G j A B).2 ≤
      14400000*branchFamilyCarrier n G.support.length j*(n+3)^3*(G.support.length+n)^2 :=
  branch_residual_positive_family_rate G j A B _
    (branch_family_carrier_bounds G j).1 (branch_family_carrier_bounds G j).2

/-- This positive report/setup charge explains why a zero-family carrier needs
its usual additive constant; it cannot literally majorize this implementation by zero. -/
theorem branch_residual_charge_positive {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) : 0 < (branchResidualCounted G j A B).2 := by
  dsimp only [branchResidualCounted]
  omega

end OracleRAM
end Paper2
