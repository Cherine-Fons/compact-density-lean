import Paper2Math.CapacitatedConstraints
import Paper2Math.CapacitatedProjection

/-!
Unconditional closure of the manuscript's fractional-index theorem over real
coloring weights. The value returned by the actual algorithm is rational; the
existence proof may use real convex coefficients, which are not output by the
algorithm. The old stronger rational-mixture sufficiency statement is not
silently substituted for this result.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math
open Paper2

/-- Every rational point satisfying the full f-matching inequalities is an
actual real convex mixture of capacitated matchings on the original copies.
The proof discharges, rather than assumes, all matching-polytope mathematics. -/
theorem matching_polytope_rational_point_real_sufficiency {n : Nat}
    (G : CompactInstance n) : RationalPointRealMatchingSufficiency G := by
  classical
  intro x hx
  let H := copyGraph G.support
  have hg := Capacitated.paper_gadget_constraints G x hx
  have hp : ∀ e b,
      (Capacitated.graph H G.capacity).degree
        (Capacitated.weight H G.capacity (fun c => (x c : ℝ))) (.inr (e,b)) = 1 :=
    Capacitated.incidence_degree H G.capacity G.capacity_pos (fun c => (x c : ℝ))
  obtain ⟨p, P, hp0, hp1, hmarg⟩ := Capacitated.constraints_project_law
    H G.capacity (fun c => (x c : ℝ)) hg hp
  exact capacity_matching_law_to_real_mixture G.support G.capacity P p hp0 hp1
    (fun c => (x c : ℝ)) hmarg

/-- The active index algorithm computes the genuine real-weight fractional
f-chromatic index. No external mathematical hypothesis occurs in the type. -/
theorem executable_index_solver_is_real_fractional_index {n : Nat}
    (G : CompactInstance n) (ha : Active G) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (executableIndexSolver G ha).value : ℝ) :=
  executable_index_solver_real_index_of_rational_point_polytope G ha
    (matching_polytope_rational_point_real_sufficiency G)

/-- Arbitrary positive capacities, empty support, and isolated vertices are
covered by the actual existing clipping-and-reindexing implementation. -/
theorem general_capacity_index_solver_is_real_fractional_index {n : Nat}
    (G : CapacityInput n) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G)) : ℝ) :=
  general_index_real_index_of_rational_point_polytope G
    (fun P _ => matching_polytope_rational_point_real_sufficiency P.graph)

/-- The exact counted implementation returns the genuine real optimum. This
uses the literal returned numerator/denominator; no reduced-fraction convention
or fractional-coloring output is imposed. -/
theorem general_index_ram_is_real_fractional_index {n : Nat} (G : CapacityInput n) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) : ℝ) :=
  general_index_ram_real_index_of_rational_point_polytope G
    (fun P _ => matching_polytope_rational_point_real_sufficiency P.graph)

/-- Any proposed real fractional index agrees with the algorithm's exact
rational output, by uniqueness of the attained covering-program optimum. -/
theorem general_index_ram_equals_any_real_index {n : Nat} (G : CapacityInput n)
    (t : ℝ) (ht : IsRealFractionalIndex G.support G.capacity t) :
    (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) : ℝ) = t :=
  real_fractional_index_unique G.support G.capacity _ t
    (general_index_ram_is_real_fractional_index G) ht

end Paper2Math
