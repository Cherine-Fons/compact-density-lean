import Paper2.MatchingDensitySolver
import Paper2.FirstIndexGeneral

/-! Fractional-index entry points using the matching-initialized density computation. -/
namespace Paper2.MatchingSeed
open UnitCost
variable {n : Nat}

theorem density_literal (G : CompactInstance n) (ha : Active G) :
    LiteralDensityResult (countedDensitySolver G ha).value :=
  (global_spec G ha (degreeRead (DegreeCost.build G).value) (by simp [degree_vector_correct])
    (StoredDensityRAM.measuredBranches G ha (DensityRAM.concreteResidualModel G))
    (StoredDensityRAM.measured_branches_correct G ha (DensityRAM.concreteResidualModel G))).2.2

/-- Run the original ordered degree maximum and index finalizer on this actual density result. -/
def activeIndex (G : CompactInstance n) (ha : Active G) : Counted (IndexResult G) :=
  let density := countedDensitySolver G ha
  let ans := FirstIndexRAM.finish G density.value
  ⟨ans.value,density.operations+ans.operations⟩

theorem active_index_refines (G : CompactInstance n) (ha : Active G) :
    (activeIndex G ha).value = FirstIndex.finish G (countedDensitySolver G ha).value :=
  FirstIndexRAM.finish_refines _ _

theorem active_index_formula (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (activeIndex G ha).value.value = max (degreeBound G) (globalDensity G) := by
  rw [active_index_refines, FirstIndex.finish, finish_index_at_vertex_value, FirstIndex.vertex_ratio,
    (counted_density_solver_certificate G ha).2.1]

theorem active_index_attains (G : CompactInstance n) (ha : Active G) :
    indexWitnessValue (activeIndex G ha).value.witness = max (degreeBound G) (globalDensity G) := by
  rw [← (activeIndex G ha).value.represents, active_index_formula]

theorem active_index_literal (G : CompactInstance n) (ha : Active G) : LiteralIndexResult (activeIndex G ha).value := by
  rw [active_index_refines]; exact finish_index_at_vertex_literal G _ (degree_vector_correct G) _ _ (density_literal G ha)

/-- Equality of degree and density selects the first maximum-degree-ratio vertex in input order. -/
theorem active_index_vertex (G : CompactInstance n) (ha : Active G) (h : globalDensity G ≤ degreeBound G) :
    FirstIndexDegree.FirstMaximum (vertexDegreeRatio G) (List.finRange n) (FirstIndex.vertex G) ∧
    (activeIndex G ha).value.witness = .vertex (FirstIndex.vertex G) := by
  refine ⟨FirstIndex.vertex_first G,?_⟩
  rw [active_index_refines]
  apply finish_index_at_vertex_on_tie
  rw [(counted_density_solver_certificate G ha).2.1, FirstIndex.vertex_ratio]
  exact h

theorem active_index_output_bits (G : CompactInstance n) (ha : Active G) :
    magnitudeBitLength (activeIndex G ha).value.value.numerator ≤ multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (activeIndex G ha).value.value.denominator ≤ multiplicityInputBits G.support+2 ∧
    indexResultPayloadBits (activeIndex G ha).value ≤ n+3*multiplicityInputBits G.support+5 := by
  have hl := active_index_literal G ha
  have hb := literal_index_result_bit_bounds G ha _ hl
  exact ⟨hb.1, hb.2, literal_index_result_payload_bits G ha _ hl⟩

theorem active_index_operations (G : CompactInstance n) (ha : Active G) :
    (activeIndex G ha).operations ≤ indexArithmeticEnvelope n G.support.length := by
  have he := IndexRAM.finish_operations_linear G (countedDensitySolver G ha).value
  have hd := (counted_density_solver_certificate G ha).2.2.2.2.2
  unfold indexArithmeticEnvelope
  unfold incidenceDimension at hd
  change (countedDensitySolver G ha).operations + (IndexRAM.finish G _).operations ≤ _
  omega

/-- The semantic equation uses the very density and degree record that the measured implementation returns. -/
def generalAnswer (G : CapacityInput n) : CapacityIndexResult G :=
  match h : prepareCapacityInput G with
  | none => .edgeless ((prepare_capacity_input_empty_iff G).mp h)
  | some P => .nonempty P h (activeIndex P.graph P.active).value

def generalIndex (G : CapacityInput n) : Counted (CapacityIndexResult G) :=
  let prepared := TrimRAM.prepare G
  match h : prepared.value with
  | none =>
    let hs := (TrimRAM.prepare_refines G).symm.trans h
    ⟨.edgeless ((prepare_capacity_input_empty_iff G).mp hs), prepared.operations+2⟩
  | some P =>
    let hs := (TrimRAM.prepare_refines G).symm.trans h
    let ans := activeIndex P.graph P.active
    ⟨.nonempty P hs ans.value, prepared.operations+ans.operations+3⟩

theorem general_index_refines (G : CapacityInput n) : (generalIndex G).value = generalAnswer G := by
  unfold generalIndex generalAnswer
  dsimp only
  split
  · rename_i h; split
    · rfl
    · rename_i P hp; rw [TrimRAM.prepare_refines, hp] at h; contradiction
  · rename_i P hp; split
    · rename_i h; rw [TrimRAM.prepare_refines, h] at hp; contradiction
    · rename_i Q hq; rw [TrimRAM.prepare_refines, hq] at hp; cases Option.some.inj hp; rfl

theorem general_index_value (G : CapacityInput n) :
    densityFractionValue (capacityIndexFraction (generalIndex G).value) =
      densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G)) := by
  rw [general_index_refines]
  unfold generalAnswer generalCapacityIndexSolver
  split
  · rename_i hn; split
    · rfl
    · rename_i _ he; rw [he] at hn; contradiction
  · rename_i P hp; split
    · rename_i hn; rw [hn] at hp; contradiction
    · rename_i Q hq; cases Option.some.inj (hq.symm.trans hp)
      exact (active_index_formula P.graph P.active).trans (executable_index_solver_formula P.graph P.active).symm

theorem general_index_operations (G : CapacityInput n) :
    (generalIndex G).operations ≤ indexArithmeticEnvelope n G.support.length+44*(n+G.support.length+1) := by
  have hp := TrimRAM.prepare_operations_linear G
  unfold generalIndex
  dsimp only
  split
  · dsimp only; omega
  · rename_i P h
    have hs : prepareCapacityInput G=some P := (TrimRAM.prepare_refines G).symm.trans h
    have hd := prepared_capacity_input_dimensions G P hs
    have hb := Nat.le_trans (active_index_operations P.graph P.active)
      (index_arithmetic_envelope_mono (m := P.graph.support.length) hd.1)
    rw [hd.2] at hb
    dsimp only; omega

theorem general_index_fraction_bits (G : CapacityInput n) :
    magnitudeBitLength (capacityIndexFraction (generalIndex G).value).numerator ≤ multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (capacityIndexFraction (generalIndex G).value).denominator ≤ multiplicityInputBits G.support+2 := by
  rw [general_index_refines]
  unfold generalAnswer
  split
  · change magnitudeBitLength 0 ≤ _ ∧ magnitudeBitLength 1 ≤ _
    have hz : magnitudeBitLength 0 = 1 := by decide
    have ho : magnitudeBitLength 1 = 1 := by decide
    rw [hz,ho]; omega
  · rename_i P hp
    have hb := active_index_output_bits P.graph P.active
    rw [prepared_capacity_input_multiplicity_bits G P hp] at hb
    exact ⟨hb.1,hb.2.1⟩

theorem general_index_prepared_witness (G : CapacityInput n) (P : ActiveCapacityInput)
    (hp : prepareCapacityInput G = some P) :
    (generalIndex G).value = .nonempty P hp (activeIndex P.graph P.active).value := by
  rw [general_index_refines]
  unfold generalAnswer
  split
  · rename_i he; rw [he] at hp; contradiction
  · rename_i Q hq; cases Option.some.inj (hq.symm.trans hp); rfl

theorem general_index_of_matching_polytope (G : CapacityInput n)
    (hpoly : ∀ P, prepareCapacityInput G=some P → MatchingPolytopeSufficiency P.graph) :
    IsFractionalIndex G.support G.capacity (densityFractionValue (capacityIndexFraction (generalIndex G).value)) := by
  rw [general_index_value]
  exact Paper2.general_index_of_matching_polytope G hpoly

end Paper2.MatchingSeed
