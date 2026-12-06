import Paper2.IndexFormulaSolver
import Paper2.FractionalIndexCharacterization
import Paper2.MatchingPolytopeBoundary

/-!
The active fractional-index corollary, with its remaining dependency visible.
The executed solver and the lower-bound witness are unconditional. Optimality
for the genuine rational covering program additionally needs an actual feasible
upper-bound cover; the matching-polytope theorem is intended to supply it.
-/

namespace Paper2

theorem index_witness_lower_bound {n : Nat} (G : CompactInstance n)
    (witness : IndexWitness G) (w : FractionalColoringWeights G.support)
    (hw : IsFractionalColoring G.support G.capacity w) :
    indexWitnessValue witness ≤ coloringTotal w := by
  cases witness with
  | vertex v => exact fractional_coloring_vertex_bound G w hw v
  | pair U ys hy => exact fractional_coloring_pair_bound G w hw U ys hy

/-- The returned witness certifies its own lower bound against every genuine
feasible coloring, independently of any polytope sufficiency theorem. -/
theorem executable_index_solver_lower_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (w : FractionalColoringWeights G.support)
    (hw : IsFractionalColoring G.support G.capacity w) :
    densityFractionValue (executableIndexSolver G ha).value ≤ coloringTotal w := by
  rw [(executableIndexSolver G ha).represents]
  exact index_witness_lower_bound G _ w hw

theorem executable_index_solver_lower_bound_on_index {n : Nat} (G : CompactInstance n)
    (ha : Active G) (t : Rat) (ht : IsFractionalIndex G.support G.capacity t) :
    densityFractionValue (executableIndexSolver G ha).value ≤ t := by
  obtain ⟨w,hw,he,_⟩ := ht
  rw [← he]
  exact executable_index_solver_lower_bound G ha w hw

/-- Conditional exactness. `hupper` is a substantive unresolved existence
obligation and is neither an axiom nor synthesized by the implementation. -/
theorem executable_index_solver_is_fractional_index {n : Nat} (G : CompactInstance n)
    (ha : Active G) (hupper : HasFloorBoundCover G) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (executableIndexSolver G ha).value) := by
  rw [executable_index_solver_formula]
  exact active_fractional_index_of_floor_bound_cover G ha hupper

/-- Specialization from the actual f-matching convex-hull sufficiency statement.
The premise is exposed in the theorem type; it is not proved by this module. -/
theorem executable_index_solver_of_matching_polytope {n : Nat} (G : CompactInstance n)
    (ha : Active G) (hpoly : MatchingPolytopeSufficiency G) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (executableIndexSolver G ha).value) := by
  obtain ⟨w,hw,he⟩ := candidate_cover_of_matching_polytope G ha hpoly
  exact executable_index_solver_is_fractional_index G ha ⟨w,hw,by rw [he]; exact Rat.le_refl⟩

/-- Actual arithmetic and witness certificate; no upper-cover premise occurs. -/
theorem active_index_formula_certificate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (IndexRAM.solve G ha).value = executableIndexSolver G ha ∧
    densityFractionValue (executableIndexSolver G ha).value =
      max (degreeBound G) (globalDensity G) ∧
    (∀ w, IsFractionalColoring G.support G.capacity w →
      indexWitnessValue (executableIndexSolver G ha).witness ≤ coloringTotal w) ∧
    (IndexRAM.solve G ha).operations ≤
      (DensityRAM.countedDensitySolver G ha).operations+24*(n+G.support.length+1) := by
  exact ⟨IndexRAM.solve_refines G ha,executable_index_solver_formula G ha,
    fun w hw => index_witness_lower_bound G _ w hw,IndexRAM.solve_extra_operations G ha⟩

end Paper2
