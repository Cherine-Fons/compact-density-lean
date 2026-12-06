import Paper2.StoredDensitySolverCost
import Paper2.StoredWitnessReconstruction
import Paper2.StoredShoreBitBounds
import Paper2.MainOperationBound

/-!
The stored-shore facade retains the original displayed operation rate.

Materialization is not described as linear in n+m: the input shore has a
proved O(n) membership charge, so its n reads cost O(n²). That work is inside
the branch adapter. The following inequalities absorb it explicitly in the
existing global budget, without enlarging the previous absolute constant.
-/

namespace Paper2
namespace StoredDensityRAM

private theorem preparation_reconstruction_bound (n m B : Nat) (hm : 1 ≤ m) :
    4*(B + StoredShoreCost.materializationBudget n (100*(n+4)) + 1) +
      4*GlobalCost.reconstructionBudget n m 1 + 60*n + 90*m + 160 ≤
    4*B + 4*GlobalCost.reconstructionBudget n m (100*(n+4)) + 60*n + 90*m + 160 := by
  have hp := Nat.mul_le_mul_right (n+4) hm
  unfold StoredShoreCost.materializationBudget GlobalCost.reconstructionBudget
  grind

/-- The new preparation plus constant-read reconstruction fits the existing
concrete composition budget on every compact support graph. -/
theorem composition_budget_le_previous {n : Nat} (G : CompactInstance n) (C : Nat) :
    compositionBudget G C (100*(n+4)) ≤ DensityRAM.compositionBudget G C (100*(n+4)) := by
  exact preparation_reconstruction_bound n G.support.length _
    (DensityRAM.compact_support_dimension_lower_bounds G).2.1

theorem counted_density_solver_previous_budget {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      DensityRAM.compositionBudget G (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4)) :=
  Nat.le_trans (counted_density_solver_operations G ha) (composition_budget_le_previous G _)

/-- Expose the original composition estimate as an inequality on its budget,
so a different implementation can use it only after proving its own count. -/
private theorem composition_monomial_bound (n m k C : Nat)
    (hC : C ≤ 2800000*OracleRAM.exactAtomicFamilyCarrier n m*(n+4)^3*(m+n+4)^2) :
    4*BranchRAM.solverBudget (2*(n+m+2)*(k+1)+1) C
        (OracleRAM.scalarBudget n m (100*(n+4))) +
      4*GlobalCost.reconstructionBudget n m (100*(n+4))+60*n+90*m+160 ≤
      1000000000*(n+m+2)*(k+1)*OracleRAM.exactAtomicFamilyCarrier n m*
        (n+4)^3*(m+n+4)^2 := by
  have hc := Nat.mul_le_mul_left (4*(2*(n+m+2)*(k+1)+1+2))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hC)
      (7*OracleRAM.scalarBudget n m (100*(n+4))+160))
  unfold BranchRAM.solverBudget OracleRAM.scalarBudget GlobalCost.reconstructionBudget
    OracleRAM.exactAtomicFamilyCarrier at *
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at *
  grind

theorem previous_composition_shifted_rate {n : Nat} (G : CompactInstance n) :
    DensityRAM.compositionBudget G (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4)) ≤
      1000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+4)^3*(G.support.length+n+4)^2 := by
  have hc := OracleRAM.residual_oracle_budget_exact_family n G.support.length
  have hb := composition_monomial_bound n G.support.length
    (9*incidenceDimension G).log2 (OracleRAM.residualOracleBudget n G.support.length) hc
  unfold DensityRAM.compositionBudget
  rw [strong_branch_fuel_formula]
  unfold incidenceDimension at hb ⊢
  exact hb

theorem counted_density_solver_shifted_rate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      1000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+4)^3*(G.support.length+n+4)^2 :=
  Nat.le_trans (counted_density_solver_previous_budget G ha) (previous_composition_shifted_rate G)

theorem counted_density_solver_graph_rate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      72000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+3)^3*(G.support.length+n)^2 := by
  have h := counted_density_solver_shifted_rate G ha
  have hd := DensityRAM.compact_support_dimension_lower_bounds G
  have hg := DensityRAM.shifted_graph_factors_le_manuscript n G.support.length hd.1 hd.2.1
  have hm := Nat.mul_le_mul_left
    (1000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
      OracleRAM.exactAtomicFamilyCarrier n G.support.length) hg
  grind

/-- Same explicit absolute constant as before, with all storage work charged. -/
theorem counted_density_solver_manuscript_rate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      864000000000*incidenceDimension G*(incidenceDimension G).log2*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+3)^3*(G.support.length+n)^2 := by
  have h := counted_density_solver_graph_rate G ha
  have hd := DensityRAM.compact_support_dimension_lower_bounds G
  have hl := DensityRAM.support_logarithmic_factor_bound (incidenceDimension G) (by omega)
  have hm := Nat.mul_le_mul_left
    (72000000000*OracleRAM.exactAtomicFamilyCarrier n G.support.length*
      (n+3)^3*(G.support.length+n)^2) hl
  grind

theorem counted_density_solver_polynomial_operations {n : Nat} (G : CompactInstance n)
    (ha : Active G) :
    (countedDensitySolver G ha).operations ≤ DensityRAM.densityOperationBudget n G.support.length :=
  Nat.le_trans (counted_density_solver_previous_budget G ha)
    (DensityRAM.composition_budget_polynomial G _ _)

/-- A combined certificate for the actual stored facade: exact result identity,
correctness, literal output bounds, and the displayed support-only rate. -/
theorem counted_density_solver_certificate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).value = executableDensitySolver G ha ∧
    DensityResultCorrect (countedDensitySolver G ha).value ∧
    magnitudeBitLength (densityResultFraction (countedDensitySolver G ha).value).numerator ≤
      multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (densityResultFraction (countedDensitySolver G ha).value).denominator ≤
      multiplicityInputBits G.support+2 ∧
    densityResultPayloadBits (countedDensitySolver G ha).value ≤
      n+3*multiplicityInputBits G.support+4 ∧
    (countedDensitySolver G ha).operations ≤
      864000000000*incidenceDimension G*(incidenceDimension G).log2*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+3)^3*(G.support.length+n)^2 := by
  have hb := counted_density_solver_output_bits G ha
  exact ⟨counted_density_solver_refines G ha, counted_density_solver_correct G ha,
    hb.1, hb.2.1, hb.2.2, counted_density_solver_manuscript_rate G ha⟩

end StoredDensityRAM
end Paper2
