import Paper2.DegreeSums
import Paper2.GlobalDensity

/-!
An explicit unit-lower-bound witness on every feasible active shore.

The selected vector takes all boundary copies when the full total is odd;
otherwise it omits exactly one copy from the first boundary support record.
The construction never expands parallel copies. Functional correctness and
the density lower bound are proved here. No operation-cost theorem is asserted.
-/

namespace Paper2

open scoped Rat

/-- Omit one copy from the first coordinate, retaining the supplied record order. -/
def omitFirstCopy : List Int → List Int
  | [] => []
  | q :: qs => (q - 1) :: qs

theorem boundary_bounds_self (qs : List Int) (hq : ∀ q ∈ qs, 0 ≤ q) :
    IntegerBoundaryBounds qs qs := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    exact .cons (hq q (by simp)) (by omega)
      (ih (fun a ha => hq a (by simp [ha])))

theorem omit_first_copy_bounded (qs : List Int) (hq : ∀ q ∈ qs, 0 < q) :
    IntegerBoundaryBounds (omitFirstCopy qs) qs := by
  cases qs with
  | nil => exact .nil
  | cons q qs =>
    have hpos := hq q (by simp)
    exact .cons (by omega) (by omega)
      (boundary_bounds_self qs (fun a ha => Int.le_of_lt (hq a (by simp [ha]))))

theorem sum_omit_first_copy (qs : List Int) (hne : qs ≠ []) :
    (omitFirstCopy qs).sum = qs.sum - 1 := by
  cases qs with
  | nil => exact False.elim (hne rfl)
  | cons q qs => simp [omitFirstCopy]; omega

theorem unit_boundary_capacities_positive {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) :
    ∀ q ∈ graphIntegerCapacities es U, 0 < q := by
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  obtain ⟨e, _, he⟩ := List.mem_map.mp ha
  have hp := e.multiplicity_pos
  omega

/-- Full boundary counts, except for one omitted copy when parity requires it. -/
def unitBoundaryCounts {n : Nat} (G : CompactInstance n) (U : Shore n) : List Int :=
  if ((shoreCapacity G U : Int) + (boundaryMultiplicity G.support U : Int)) % 2 = 1
  then graphIntegerCapacities G.support U
  else omitFirstCopy (graphIntegerCapacities G.support U)

theorem unit_boundary_counts_bounded {n : Nat} (G : CompactInstance n) (U : Shore n) :
    GraphIntegerBoundaryCounts G.support U (unitBoundaryCounts G U) := by
  unfold unitBoundaryCounts
  split
  · exact boundary_bounds_self _ (graph_integer_capacities_nonneg G.support U)
  · exact omit_first_copy_bounded _ (unit_boundary_capacities_positive G.support U)

/-- The concrete vector's sum is the greatest feasible parity-compatible total. -/
theorem unit_boundary_counts_sum {n : Nat} (G : CompactInstance n) (U : Shore n)
    (hne : ∃ ys, CompactAdmissible G U ys) :
    (unitBoundaryCounts G U).sum =
      upperEndpoint (shoreCapacity G U : Int) (boundaryMultiplicity G.support U : Int) := by
  obtain ⟨ys, hy⟩ := hne
  have hu := upper_endpoint_feasible (fixed_shore_selection_scalar_feasible hy.2)
  unfold unitBoundaryCounts upperEndpoint
  split
  · exact sum_graph_integer_capacities G.support U
  · rename_i hpar
    have hb : 1 ≤ (boundaryMultiplicity G.support U : Int) := by
      have hz := hu.1
      simp only [upperEndpoint, ite_eq_right hpar] at hz
      omega
    have hqs : graphIntegerCapacities G.support U ≠ [] := by
      intro hnil
      have hsum := sum_graph_integer_capacities G.support U
      rw [hnil] at hsum
      simp only [List.sum_nil] at hsum
      omega
    rw [sum_omit_first_copy _ hqs, sum_graph_integer_capacities]

theorem unit_boundary_counts_admissible {n : Nat} (G : CompactInstance n)
    (U : Shore n) (hne : ∃ ys, CompactAdmissible G U ys) :
    CompactAdmissible G U (unitBoundaryCounts G U) := by
  obtain ⟨ys, hy⟩ := hne
  have hu := upper_endpoint_feasible (fixed_shore_selection_scalar_feasible hy.2)
  have hsum := unit_boundary_counts_sum G U ⟨ys, hy⟩
  refine ⟨hy.1, unit_boundary_counts_bounded G U, ?_, ?_⟩
  · simpa only [hsum] using hu.2.2.1
  · simpa only [hsum] using hu.2.2.2

/-- Under the active shore bound, the upper feasible endpoint has value at least one. -/
theorem scalar_upper_endpoint_at_least_one (s e b x : Int)
    (hactive : s ≤ 2 * e + b) (hx : scalarFeasible s b x) :
    (1 : Rat) ≤ scalarDensity s e (upperEndpoint s b) := by
  have hu := upper_endpoint_feasible hx
  have hd := scalar_denominator_pos hu.2.2.2
  change (1 : Int) /. 1 ≤ (2 * (e + upperEndpoint s b)) /. (s + upperEndpoint s b - 1)
  apply (positive_fractions_le_iff _ _ _ _ (by omega) hd).mpr
  unfold upperEndpoint
  split <;> omega

/-- Every feasible shore of an active instance yields this explicit unit witness. -/
theorem unit_boundary_counts_at_least_one {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (U : Shore n) (hne : ∃ ys, CompactAdmissible G U ys) :
    (1 : Rat) ≤ compactPairDensity G U (unitBoundaryCounts G U) := by
  obtain ⟨ys, hy⟩ := hne
  have hbound := active_shore_capacity_le_internal_boundary G hactive U
  have hsum := unit_boundary_counts_sum G U ⟨ys, hy⟩
  unfold compactPairDensity boundaryVectorDensity
  rw [hsum]
  apply scalar_upper_endpoint_at_least_one _ _ _ ys.sum
  · omega
  · exact fixed_shore_selection_scalar_feasible hy.2

/-- The constructor has exactly the all-copies or single-omission shape in the paper. -/
theorem unit_boundary_counts_shape {n : Nat} (G : CompactInstance n) (U : Shore n) :
    unitBoundaryCounts G U = graphIntegerCapacities G.support U ∨
      unitBoundaryCounts G U = omitFirstCopy (graphIntegerCapacities G.support U) := by
  unfold unitBoundaryCounts
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem active_unit_witness_exists {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U ys, CompactAdmissible G U ys ∧ (1 : Rat) ≤ compactPairDensity G U ys := by
  obtain ⟨U, ys, hy⟩ := hne
  exact ⟨U, unitBoundaryCounts G U, unit_boundary_counts_admissible G U ⟨ys, hy⟩,
    unit_boundary_counts_at_least_one G hactive U ⟨ys, hy⟩⟩

/-- The global mathematical density has the claimed unit lower bound. -/
theorem active_density_at_least_one {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (hne : ∃ U ys, CompactAdmissible G U ys) :
    (1 : Rat) ≤ globalDensity G := by
  obtain ⟨U, ys, hy, hvalue⟩ := active_unit_witness_exists G hactive hne
  exact Rat.le_trans hvalue (globalDensity_dominates G U ys hy)

end Paper2
