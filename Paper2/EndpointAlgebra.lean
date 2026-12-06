import Std

/-!
Algebraic pilot for Paper 2.

These lemmas are integer polynomial identities underlying fixed-shore
ratio comparisons. They do not assert the endpoint reduction, positivity
of denominators, graph-domain admissibility, or algorithmic complexity.
-/

namespace Paper2

/-- The cross-product difference for consecutive boundary totals. -/
theorem endpoint_step_cross_identity (s e x : Int) :
    (e + x + 1) * (s + x - 1) - (e + x) * (s + x) = s - e - 1 := by
  grind

/-- The cross-product difference for any two boundary totals. -/
theorem endpoint_cross_identity (s e a b : Int) :
    (e + b) * (s + a - 1) - (e + a) * (s + b - 1) =
      (b - a) * (s - e - 1) := by
  grind

end Paper2
