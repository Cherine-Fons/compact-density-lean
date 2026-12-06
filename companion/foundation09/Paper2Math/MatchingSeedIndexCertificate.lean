import Paper2.MatchingIndexSolver
import Paper2Math.FullIndexCertificate
import Paper2Math.ExactFractionalColoring
import Paper2Math.RationalMatchingPolytope

/-! Connect the ordered algorithms themselves to the fractional coloring program. -/
set_option autoImplicit false

namespace Paper2Math
open Paper2

theorem matching_seed_active_index_is_real_optimum {n : Nat} (G : CompactInstance n) (ha : Active G) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (MatchingSeed.activeIndex G ha).value.value : ℝ) := by
  rw [MatchingSeed.active_index_formula]
  exact active_real_fractional_index_formula G ha

theorem matching_seed_general_index_is_real_optimum {n : Nat} (G : CapacityInput n) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (MatchingSeed.generalIndex G).value) : ℝ) := by
  rw [MatchingSeed.general_index_value, ← GeneralIndexRAM.solve_refines G]
  exact general_index_ram_is_real_fractional_index G

theorem matching_seed_general_index_is_canonical_optimum {n : Nat} (G : CapacityInput n) :
    IsCanonicalFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (MatchingSeed.generalIndex G).value) : ℝ) := by
  rw [MatchingSeed.general_index_value, ← GeneralIndexRAM.solve_refines G]
  exact general_index_ram_is_canonical_fractional_index G

theorem matching_seed_general_index_is_exact_cover_optimum {n : Nat} (G : CapacityInput n) :
    IsCanonicalExactIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (MatchingSeed.generalIndex G).value) : ℝ) := by
  rw [MatchingSeed.general_index_value, ← GeneralIndexRAM.solve_refines G]
  exact general_index_ram_is_canonical_exact_index G

theorem matching_seed_general_index_is_rational_optimum {n : Nat} (G : CapacityInput n) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (MatchingSeed.generalIndex G).value)) := by
  rw [MatchingSeed.general_index_value, ← GeneralIndexRAM.solve_refines G]
  exact general_index_ram_is_rational_fractional_index G

end Paper2Math
