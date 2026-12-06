import Paper2.FirstIndexSolver

/-! The counted general-capacity index facade retains the actual prepared instance.
A nonempty answer uses the first maximum in that prepared instance's vertex order. -/
set_option autoImplicit false

namespace Paper2
namespace FirstGeneralIndex

def solve {n : Nat} (G : CapacityInput n) : CapacityIndexResult G :=
  match h : prepareCapacityInput G with
  | none => .edgeless ((prepare_capacity_input_empty_iff G).mp h)
  | some P => .nonempty P h (FirstIndex.solve P.graph P.active)

theorem general_index_edgeless_iff {n : Nat} (G : CapacityInput n) :
    capacityIndexReportsEdgeless (solve G)=true ↔ G.support=[] := by
  unfold solve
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
    capacityIndexFraction (solve G)=zeroDensityFraction ∧
    capacityIndexReportsEdgeless (solve G)=true := by
  unfold solve
  have hp := (prepare_capacity_input_empty_iff G).mpr he
  split
  · exact ⟨rfl,rfl⟩
  · rename_i P h
    rw [h] at hp
    contradiction


theorem solve_on_prepared {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G = some P) :
    solve G = .nonempty P hp (FirstIndex.solve P.graph P.active) := by
  unfold solve
  split
  · rename_i h
    rw [h] at hp
    contradiction
  · rename_i Q hq
    have he : Q = P := Option.some.inj (hq.symm.trans hp)
    cases he
    rfl

theorem solve_preserves_value {n : Nat} (G : CapacityInput n) :
    densityFractionValue (capacityIndexFraction (solve G)) =
      densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G)) := by
  unfold solve
  split
  · rename_i h
    have he := (prepare_capacity_input_empty_iff G).mp h
    rw [(Paper2.general_index_edgeless_output G he).1]
    rfl
  · rename_i P h
    unfold generalCapacityIndexSolver
    split
    · rename_i he
      rw [he] at h
      contradiction
    · rename_i Q hq
      have he : Q = P := Option.some.inj (hq.symm.trans h)
      cases he
      exact FirstIndex.solve_preserves_value _ _

theorem solve_fraction_bits {n : Nat} (G : CapacityInput n) :
    magnitudeBitLength (capacityIndexFraction (solve G)).numerator ≤ multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (capacityIndexFraction (solve G)).denominator ≤ multiplicityInputBits G.support+2 := by
  unfold solve
  split
  · change magnitudeBitLength 0 ≤ _ ∧ magnitudeBitLength 1 ≤ _
    have hz : magnitudeBitLength 0 = 1 := by decide
    have ho : magnitudeBitLength 1 = 1 := by decide
    rw [hz,ho]
    omega
  · rename_i P hp
    have hb := FirstIndexRAM.solve_output_bits P.graph P.active
    rw [FirstIndexRAM.solve_refines,prepared_capacity_input_multiplicity_bits G P hp] at hb
    exact ⟨hb.1,hb.2.1⟩

end FirstGeneralIndex

namespace FirstGeneralIndexRAM

def solve {n : Nat} (G : CapacityInput n) : UnitCost.Counted (CapacityIndexResult G) :=
  let prepared := TrimRAM.prepare G
  match h : prepared.value with
  | none =>
    let hs : prepareCapacityInput G=none := (TrimRAM.prepare_refines G).symm.trans h
    ⟨.edgeless ((prepare_capacity_input_empty_iff G).mp hs),prepared.operations+2⟩
  | some P =>
    let hs : prepareCapacityInput G=some P := (TrimRAM.prepare_refines G).symm.trans h
    let answer := FirstIndexRAM.solve P.graph P.active
    ⟨.nonempty P hs answer.value,prepared.operations+answer.operations+3⟩

theorem solve_refines {n : Nat} (G : CapacityInput n) :
    (solve G).value=FirstGeneralIndex.solve G := by
  unfold solve
  dsimp only
  split
  · rename_i h
    have hs : prepareCapacityInput G=none := (TrimRAM.prepare_refines G).symm.trans h
    unfold FirstGeneralIndex.solve
    split
    · rfl
    · rename_i P hp
      rw [hp] at hs
      contradiction
  · rename_i P hp
    have hs : prepareCapacityInput G=some P := (TrimRAM.prepare_refines G).symm.trans hp
    unfold FirstGeneralIndex.solve
    split
    · rename_i h
      rw [h] at hs
      contradiction
    · rename_i Q hq
      have he : P=Q := Option.some.inj (hs.symm.trans hq)
      cases he
      dsimp only
      rw [FirstIndexRAM.solve_refines]

theorem solve_operations {n : Nat} (G : CapacityInput n) :
    (solve G).operations≤indexArithmeticEnvelope n G.support.length+
      44*(n+G.support.length+1) := by
  have hp := TrimRAM.prepare_operations_linear G
  unfold solve
  dsimp only
  split
  · dsimp only
    omega
  · rename_i P h
    have hs : prepareCapacityInput G=some P := (TrimRAM.prepare_refines G).symm.trans h
    have hd := prepared_capacity_input_dimensions G P hs
    have hb := Nat.le_trans (FirstIndexRAM.solve_manuscript_rate P.graph P.active)
      (index_arithmetic_envelope_mono (m := P.graph.support.length) hd.1)
    rw [hd.2] at hb
    dsimp only
    omega

theorem solve_polynomial_operations {n : Nat} (G : CapacityInput n) :
    (solve G).operations≤indexPolynomialEnvelope n G.support.length+
      44*(n+G.support.length+1) := by
  have h := solve_operations G
  have hp := index_arithmetic_envelope_polynomial n G.support.length
  omega


theorem solve_on_prepared {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G = some P) :
    (solve G).value = .nonempty P hp (FirstIndexRAM.solve P.graph P.active).value := by
  rw [solve_refines, FirstIndexRAM.solve_refines, FirstGeneralIndex.solve_on_prepared G P hp]

theorem solve_preserves_value {n : Nat} (G : CapacityInput n) :
    densityFractionValue (capacityIndexFraction (solve G).value) =
      densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) := by
  rw [solve_refines,GeneralIndexRAM.solve_refines, FirstGeneralIndex.solve_preserves_value]

theorem solve_fraction_bits {n : Nat} (G : CapacityInput n) :
    magnitudeBitLength (capacityIndexFraction (solve G).value).numerator ≤ multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (capacityIndexFraction (solve G).value).denominator ≤ multiplicityInputBits G.support+2 := by
  rw [solve_refines]
  exact FirstGeneralIndex.solve_fraction_bits G

theorem solve_prepared_payload_bits {n : Nat} (G : CapacityInput n) (P : ActiveCapacityInput)
    (hp : prepareCapacityInput G = some P) :
    indexResultPayloadBits (FirstIndexRAM.solve P.graph P.active).value ≤ n+3*multiplicityInputBits G.support+5 := by
  have hb := (FirstIndexRAM.solve_output_bits P.graph P.active).2.2
  rw [prepared_capacity_input_multiplicity_bits G P hp] at hb
  have hd := (prepared_capacity_input_dimensions G P hp).1
  omega

theorem solve_edgeless_output {n : Nat} (G : CapacityInput n) (he : G.support = []) :
    capacityIndexFraction (solve G).value = zeroDensityFraction ∧
    capacityIndexReportsEdgeless (solve G).value = true := by
  rw [solve_refines]
  exact FirstGeneralIndex.general_index_edgeless_output G he

theorem solve_index_of_matching_polytope {n : Nat} (G : CapacityInput n)
    (hpoly : ∀ P, prepareCapacityInput G=some P → MatchingPolytopeSufficiency P.graph) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (solve G).value)) := by
  rw [solve_preserves_value]
  exact GeneralIndexRAM.solve_index_of_matching_polytope G hpoly

end FirstGeneralIndexRAM
end Paper2
