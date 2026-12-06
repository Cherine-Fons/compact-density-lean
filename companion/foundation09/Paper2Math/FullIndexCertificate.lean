import Paper2Math.MatchingPolytopeClosure
import Paper2.PreparedInputBits

/-!
Public real-index entry points: the exact returned value, the support-only
arithmetic/comparison bound, and literal stored output sizes. The previously
checked component bounds for preprocessing and intermediate arithmetic retain
their explicit scopes in Paper2.PreparedInputBits and its imports.
-/
namespace Paper2Math
open Paper2

/-- The manuscript's active degree/density formula is an attained real-weight
covering optimum, without a polytope or external-result hypothesis. -/
theorem active_real_fractional_index_formula {n : Nat} (G : CompactInstance n)
    (ha : Active G) :
    IsRealFractionalIndex G.support G.capacity
      ((max (degreeBound G) (globalDensity G) : Rat) : ℝ) := by
  have h := executable_index_solver_is_real_fractional_index G ha
  rw [executable_index_solver_formula] at h
  exact h

/-- The full expanded floor-family formula has the same genuine real optimum. -/
theorem active_real_fractional_index_floor_formula {n : Nat} (G : CompactInstance n)
    (ha : Active G) :
    IsRealFractionalIndex G.support G.capacity
      ((max (degreeBound G) (expandedFloorGamma G) : Rat) : ℝ) := by
  rw [active_expanded_floor_normalization G ha]
  exact active_real_fractional_index_formula G ha

/-- Semantic correctness and the already proved operation/output bounds apply
to one and the same actual counted result on arbitrary positive capacities.
The convex decomposition used in the proof is not executed by the algorithm. -/
theorem general_index_value_cost_output_certificate {n : Nat} (G : CapacityInput n) :
    let answer := GeneralIndexRAM.solve G
    let value := capacityIndexFraction answer.value
    IsRealFractionalIndex G.support G.capacity (densityFractionValue value : ℝ) ∧
      0 ≤ value.numerator ∧ 0 < value.denominator ∧
      answer.operations ≤ indexArithmeticEnvelope n G.support.length +
        44 * (n + G.support.length + 1) ∧
      magnitudeBitLength value.numerator ≤ multiplicityInputBits G.support + 2 ∧
      magnitudeBitLength value.denominator ≤ multiplicityInputBits G.support + 2 := by
  dsimp only
  exact ⟨general_index_ram_is_real_fractional_index G,
    (capacityIndexFraction (GeneralIndexRAM.solve G).value).numerator_nonneg,
    (capacityIndexFraction (GeneralIndexRAM.solve G).value).denominator_pos,
    GeneralIndexRAM.solve_operations G,
    (GeneralIndexRAM.solve_fraction_bits G).1,
    (GeneralIndexRAM.solve_fraction_bits G).2⟩

end Paper2Math
