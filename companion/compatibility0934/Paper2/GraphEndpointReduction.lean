import Paper2.GraphIntegerBridge
import Paper2.ParityEndpoints

/-!
Lift the proved scalar endpoint maximum to bounded integer count lists on a
fixed graph shore. The aggregate shore capacity `s` is an explicit positive
integer parameter in this module. Its later specialization to the sum of the
instance's vertex capacities is separate. No complexity bound is asserted.
-/

namespace Paper2

/-- Boundary-coordinate feasibility for a fixed shore and supplied capacity sum.
Nonemptiness of the shore is a separate hypothesis of the eventual graph theorem. -/
def FixedShoreSelection {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (s : Int) (ys : List Int) : Prop :=
  GraphIntegerBoundaryCounts es U ys ∧
    (s + ys.sum) % 2 = 1 ∧ 3 ≤ s + ys.sum

def boundaryVectorDensity {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (s : Int) (ys : List Int) : Rat :=
  scalarDensity s (internalMultiplicity es U : Int) ys.sum

/-- Every bounded admissible vector supplies a feasible scalar total. -/
theorem fixed_shore_selection_scalar_feasible {n : Nat}
    {es : List (SupportEdge n)} {U : Shore n} {s : Int} {ys : List Int}
    (h : FixedShoreSelection es U s ys) :
    scalarFeasible s (boundaryMultiplicity es U : Int) ys.sum := by
  have hsum := (graph_integer_boundary_total_realizable_iff es U ys.sum).mpr
    ⟨ys, h.1, rfl⟩
  exact ⟨hsum.1, hsum.2, h.2.1, h.2.2⟩

/-- Every feasible scalar total is realized by an admissible boundary vector. -/
theorem scalar_feasible_has_fixed_shore_selection {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) (s x : Int)
    (hx : scalarFeasible s (boundaryMultiplicity es U : Int) x) :
    ∃ ys : List Int, FixedShoreSelection es U s ys ∧ ys.sum = x := by
  obtain ⟨ys, hb, hsum⟩ := (graph_integer_boundary_total_realizable_iff es U x).mp
    ⟨hx.1, hx.2.1⟩
  refine ⟨ys, ⟨hb, ?_, ?_⟩, hsum⟩
  · simpa only [hsum] using hx.2.2.1
  · simpa only [hsum] using hx.2.2.2

/-- An attained rational endpoint optimum over actual graph boundary-count lists.
The capacity sum is explicit; global shore optimization and costs are not included. -/
theorem graph_boundary_endpoint_maximum {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) (s : Int) (hs : 1 ≤ s)
    (hne : ∃ ys : List Int, FixedShoreSelection es U s ys) :
    ∃ best : List Int, FixedShoreSelection es U s best ∧
      (best.sum = lowerEndpoint s ∨
        best.sum = upperEndpoint s (boundaryMultiplicity es U : Int)) ∧
      ∀ ys : List Int, FixedShoreSelection es U s ys →
        boundaryVectorDensity es U s ys ≤ boundaryVectorDensity es U s best := by
  have hscalar : ∃ x, scalarFeasible s (boundaryMultiplicity es U : Int) x := by
    obtain ⟨ys, hy⟩ := hne
    exact ⟨ys.sum, fixed_shore_selection_scalar_feasible hy⟩
  obtain ⟨z, hz, hendpoint, hmaximum⟩ := scalar_endpoint_maximum
    s (internalMultiplicity es U : Int) (boundaryMultiplicity es U : Int) hs hscalar
  obtain ⟨best, hbest, hsum⟩ := scalar_feasible_has_fixed_shore_selection es U s z hz
  refine ⟨best, hbest, ?_, ?_⟩
  · simpa only [hsum] using hendpoint
  · intro ys hys
    unfold boundaryVectorDensity
    rw [hsum]
    exact hmaximum ys.sum (fixed_shore_selection_scalar_feasible hys)

end Paper2
