import Paper2.FirstEndpointSolverCost
import Paper2.StoredDensityMainBound

/-!
The manuscript-rate certificate for the first-eligible L1 implementation.

The actual measured reconstruction is bounded before invoking the predecessor
budget inequality. No comparison of two implementations follows merely from
sharing an upper bound. The new actual count, including charged branch-shore
materialization and endpoint dispatch, satisfies the same displayed rate.
-/

namespace Paper2
namespace FirstEndpointRAM

theorem counted_density_solver_previous_budget {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      DensityRAM.compositionBudget G (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4)) :=
  Nat.le_trans (counted_density_solver_operations G ha) (StoredDensityRAM.composition_budget_le_previous G _)

theorem counted_density_solver_shifted_rate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      1000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+4)^3*(G.support.length+n+4)^2 :=
  Nat.le_trans (counted_density_solver_previous_budget G ha) (StoredDensityRAM.previous_composition_shifted_rate G)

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

/-- A combined certificate for the actual corrected facade: exact refinement to
first-edge semantics, correctness, literal output bits and the unchanged rate. -/
theorem counted_density_solver_certificate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).value = FirstEndpointGlobal.executableDensitySolver G ha ∧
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

end FirstEndpointRAM
end Paper2
