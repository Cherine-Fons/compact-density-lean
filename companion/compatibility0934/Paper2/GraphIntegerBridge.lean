import Paper2.CompactGraph
import Paper2.IntegerBoundaryCounts

/-!
Integer coordinates aligned with the graph's actual boundary records.

The representation is a list in the supplied support order. This module
composes the graph filtering proof with the integer interval-sum theorem.
Equivalence to an abstract edge-indexed function, and optimization, remain
separate obligations.
-/

namespace Paper2

def graphIntegerCapacities {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) : List Int :=
  (boundaryCapacities es U).map (fun q : Nat => (q : Int))

def GraphIntegerBoundaryCounts {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (ys : List Int) : Prop :=
  IntegerBoundaryBounds ys (graphIntegerCapacities es U)

theorem graph_integer_capacities_nonneg {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) :
    ∀ q ∈ graphIntegerCapacities es U, 0 ≤ q := by
  intro q hq
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
  omega

theorem sum_graph_integer_capacities {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) :
    (graphIntegerCapacities es U).sum = (boundaryMultiplicity es U : Int) := by
  unfold graphIntegerCapacities
  rw [sum_natCast_list, sum_boundary_capacities]

/-- The paper's integer boundary totals, using the actual filtered edge list. -/
theorem graph_integer_boundary_total_realizable_iff {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) (t : Int) :
    (0 ≤ t ∧ t ≤ (boundaryMultiplicity es U : Int)) ↔
      ∃ ys : List Int, GraphIntegerBoundaryCounts es U ys ∧ ys.sum = t := by
  have h := integer_boundary_count_realizable_iff
    (graphIntegerCapacities es U) (graph_integer_capacities_nonneg es U) t
  rw [sum_graph_integer_capacities es U] at h
  exact h

/-- An explicit integer count list attaining every feasible graph-boundary total. -/
theorem fill_graph_integer_boundary_counts {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) (t : Int)
    (ht0 : 0 ≤ t) (htb : t ≤ (boundaryMultiplicity es U : Int)) :
    GraphIntegerBoundaryCounts es U
      (fillIntegerBoundaryCounts (graphIntegerCapacities es U) t) ∧
      (fillIntegerBoundaryCounts (graphIntegerCapacities es U) t).sum = t := by
  constructor
  · exact fillIntegerBoundaryCounts_bounded (graphIntegerCapacities es U)
      (graph_integer_capacities_nonneg es U) t
  · apply sum_fillIntegerBoundaryCounts (graphIntegerCapacities es U)
      (graph_integer_capacities_nonneg es U) t ht0
    simpa only [sum_graph_integer_capacities] using htb

private theorem integer_boundary_bounds_length {ys qs : List Int}
    (h : IntegerBoundaryBounds ys qs) : ys.length = qs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simpa only [List.length_cons] using congrArg Nat.succ ih

theorem graph_integer_boundary_counts_length {n : Nat}
    {es : List (SupportEdge n)} {U : Shore n} {ys : List Int}
    (h : GraphIntegerBoundaryCounts es U ys) :
    ys.length = (boundaryEdges es U).length := by
  have hl := integer_boundary_bounds_length h
  simpa only [graphIntegerCapacities, boundaryCapacities, List.length_map] using hl

end Paper2
