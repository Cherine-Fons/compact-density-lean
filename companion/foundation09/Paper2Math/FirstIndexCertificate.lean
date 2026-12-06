import Paper2.FirstIndexGeneral
import Paper2Math.FullIndexCertificate
import Paper2Math.ExactFractionalColoring
import Paper2Math.RationalMatchingPolytope

/-! Connect the ordered algorithms themselves to the fractional coloring program. -/
set_option autoImplicit false

namespace Paper2Math
open Paper2

theorem first_active_index_is_real_optimum {n : Nat} (G : CompactInstance n) (ha : Active G) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (FirstIndexRAM.solve G ha).value.value : ℝ) := by
  rw [FirstIndexRAM.solve_refines, FirstIndex.solve_formula]
  exact active_real_fractional_index_formula G ha

theorem first_general_index_is_real_optimum {n : Nat} (G : CapacityInput n) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (FirstGeneralIndexRAM.solve G).value) : ℝ) := by
  rw [FirstGeneralIndexRAM.solve_preserves_value]
  exact general_index_ram_is_real_fractional_index G

theorem first_general_index_is_canonical_optimum {n : Nat} (G : CapacityInput n) :
    IsCanonicalFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (FirstGeneralIndexRAM.solve G).value) : ℝ) := by
  rw [FirstGeneralIndexRAM.solve_preserves_value]
  exact general_index_ram_is_canonical_fractional_index G

theorem first_general_index_is_exact_cover_optimum {n : Nat} (G : CapacityInput n) :
    IsCanonicalExactIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (FirstGeneralIndexRAM.solve G).value) : ℝ) := by
  rw [FirstGeneralIndexRAM.solve_preserves_value]
  exact general_index_ram_is_canonical_exact_index G

theorem first_general_index_is_rational_optimum {n : Nat} (G : CapacityInput n) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (FirstGeneralIndexRAM.solve G).value)) := by
  rw [FirstGeneralIndexRAM.solve_preserves_value]
  exact general_index_ram_is_rational_fractional_index G

end Paper2Math
