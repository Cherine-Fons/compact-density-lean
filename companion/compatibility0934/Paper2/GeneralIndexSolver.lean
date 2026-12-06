import Paper2.ActiveIndexCertificate
import Paper2.ClippedIndexEquivalence

/-!
The general-capacity wrapper includes empty support and isolated vertices.
Every nonempty output retains its actual prepared active instance and witness.
A pair is certified for that clipped instance, not asserted to be admissible
for the original capacities. Index preservation uses actual covering-program
equivalence; index optimality still exposes matching-polytope sufficiency.
The semantic preparation uses list ranks. Its linear indexed refinement and
cost are separate from the mathematical correctness proved here.
-/

namespace Paper2

inductive CapacityIndexResult {n : Nat} (G : CapacityInput n) where
  | edgeless (empty_support : G.support=[])
  | nonempty (prepared : ActiveCapacityInput)
      (preparation : prepareCapacityInput G=some prepared) (answer : IndexResult prepared.graph)

def capacityIndexFraction {n : Nat} {G : CapacityInput n} : CapacityIndexResult G → DensityFraction
  | .edgeless _ => zeroDensityFraction
  | .nonempty _ _ answer => answer.value

def capacityIndexReportsEdgeless {n : Nat} {G : CapacityInput n} : CapacityIndexResult G → Bool
  | .edgeless _ => true
  | .nonempty _ _ _ => false

def generalCapacityIndexSolver {n : Nat} (G : CapacityInput n) : CapacityIndexResult G :=
  match h : prepareCapacityInput G with
  | none => .edgeless ((prepare_capacity_input_empty_iff G).mp h)
  | some P => .nonempty P h (executableIndexSolver P.graph P.active)

theorem general_index_edgeless_iff {n : Nat} (G : CapacityInput n) :
    capacityIndexReportsEdgeless (generalCapacityIndexSolver G)=true ↔ G.support=[] := by
  unfold generalCapacityIndexSolver
  split
  · rename_i h
    have he := (prepare_capacity_input_empty_iff G).mp h
    simp only [capacityIndexReportsEdgeless,he]
  · rename_i P h
    have he : G.support≠[] := by
      intro he
      have hh := (prepare_capacity_input_empty_iff G).mpr he
      rw [h] at hh
      contradiction
    simp only [capacityIndexReportsEdgeless,Bool.false_eq_true,he]

theorem general_index_edgeless_output {n : Nat} (G : CapacityInput n) (he : G.support=[]) :
    capacityIndexFraction (generalCapacityIndexSolver G)=zeroDensityFraction ∧
    capacityIndexReportsEdgeless (generalCapacityIndexSolver G)=true := by
  unfold generalCapacityIndexSolver
  have hp := (prepare_capacity_input_empty_iff G).mpr he
  split
  · exact ⟨rfl,rfl⟩
  · rename_i P h
    rw [h] at hp
    contradiction

/-- Any correctly tagged prepared-instance witness is a lower bound on the
original genuine index, even when it is not an original-capacity admissible pair. -/
theorem capacity_index_result_lower_bound {n : Nat} (G : CapacityInput n)
    (answer : CapacityIndexResult G) (t : Rat) (ht : IsFractionalIndex G.support G.capacity t) :
    densityFractionValue (capacityIndexFraction answer)≤t := by
  cases answer with
  | edgeless he =>
    change densityFractionValue zeroDensityFraction≤t
    rw [zero_density_fraction_value]
    obtain ⟨w,hw,heq,_⟩ := ht
    rw [← heq]
    exact fractional_coloring_total_nonnegative G.support G.capacity w hw
  | nonempty P hp answer =>
    have hi := (prepared_capacity_input_index G P hp t).mp ht
    obtain ⟨w,hw,he,_⟩ := hi
    change densityFractionValue answer.value≤t
    rw [answer.represents,← he]
    exact index_witness_lower_bound P.graph answer.witness w hw

theorem general_index_lower_bound {n : Nat} (G : CapacityInput n) (t : Rat)
    (ht : IsFractionalIndex G.support G.capacity t) :
    densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G))≤t :=
  capacity_index_result_lower_bound G (generalCapacityIndexSolver G) t ht

/-- Exactness for arbitrary capacities follows once the genuine upper-cover
obligation is discharged on the actual prepared active instance. -/
theorem general_index_of_floor_bound_cover {n : Nat} (G : CapacityInput n)
    (hupper : ∀ P, prepareCapacityInput G=some P → HasFloorBoundCover P.graph) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G))) := by
  unfold generalCapacityIndexSolver
  split
  · rename_i h
    change IsFractionalIndex G.support G.capacity (densityFractionValue zeroDensityFraction)
    rw [zero_density_fraction_value]
    exact capacity_input_empty_index G ((prepare_capacity_input_empty_iff G).mp h)
  · rename_i P h
    apply (prepared_capacity_input_index G P h _).mpr
    exact executable_index_solver_is_fractional_index P.graph P.active (hupper P h)

/-- The sole imported mathematical premise is shown explicitly on the
prepared instance. Edgeless input requires no such premise. -/
theorem general_index_of_matching_polytope {n : Nat} (G : CapacityInput n)
    (hpoly : ∀ P, prepareCapacityInput G=some P → MatchingPolytopeSufficiency P.graph) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G))) := by
  apply general_index_of_floor_bound_cover G
  intro P h
  obtain ⟨w,hw,he⟩ := candidate_cover_of_matching_polytope P.graph P.active (hpoly P h)
  exact ⟨w,hw,by rw [he]; exact Rat.le_refl⟩

theorem general_index_fraction_valid {n : Nat} (G : CapacityInput n) :
    0≤(capacityIndexFraction (generalCapacityIndexSolver G)).numerator ∧
    0<(capacityIndexFraction (generalCapacityIndexSolver G)).denominator :=
  ⟨(capacityIndexFraction (generalCapacityIndexSolver G)).numerator_nonneg,
    (capacityIndexFraction (generalCapacityIndexSolver G)).denominator_pos⟩

end Paper2
