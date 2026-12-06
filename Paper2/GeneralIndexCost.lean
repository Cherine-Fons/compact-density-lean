import Paper2.GeneralIndexBits
import Paper2.TrimPreprocessingCost
import Paper2.IndexOperationBound

/-!
The complete counted arbitrary-capacity wrapper. Actual array-based clipping
and isolate removal feed the active index-formula solver. The original n,m
bound includes both preprocessing and result selection. Exact interpretation
as the fractional coloring optimum still carries the explicit polytope premise.
-/
namespace Paper2
namespace GeneralIndexRAM

def solve {n : Nat} (G : CapacityInput n) : UnitCost.Counted (CapacityIndexResult G) :=
  let prepared := TrimRAM.prepare G
  match h : prepared.value with
  | none =>
    let hs : prepareCapacityInput G=none := (TrimRAM.prepare_refines G).symm.trans h
    ⟨.edgeless ((prepare_capacity_input_empty_iff G).mp hs),prepared.operations+2⟩
  | some P =>
    let hs : prepareCapacityInput G=some P := (TrimRAM.prepare_refines G).symm.trans h
    let answer := IndexRAM.solve P.graph P.active
    ⟨.nonempty P hs answer.value,prepared.operations+answer.operations+3⟩

theorem solve_refines {n : Nat} (G : CapacityInput n) :
    (solve G).value=generalCapacityIndexSolver G := by
  unfold solve
  dsimp only
  split
  · rename_i h
    have hs : prepareCapacityInput G=none := (TrimRAM.prepare_refines G).symm.trans h
    unfold generalCapacityIndexSolver
    split
    · rfl
    · rename_i P hp
      rw [hp] at hs
      contradiction
  · rename_i P hp
    have hs : prepareCapacityInput G=some P := (TrimRAM.prepare_refines G).symm.trans hp
    unfold generalCapacityIndexSolver
    split
    · rename_i h
      rw [h] at hs
      contradiction
    · rename_i Q hq
      have he : P=Q := Option.some.inj (hs.symm.trans hq)
      cases he
      dsimp only
      rw [IndexRAM.solve_refines]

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
    have hb := index_solver_original_dimension_bound P.graph P.active hd.1
    rw [hd.2] at hb
    dsimp only
    omega

theorem solve_polynomial_operations {n : Nat} (G : CapacityInput n) :
    (solve G).operations≤indexPolynomialEnvelope n G.support.length+
      44*(n+G.support.length+1) := by
  have h := solve_operations G
  have hp := index_arithmetic_envelope_polynomial n G.support.length
  omega

theorem solve_fraction_bits {n : Nat} (G : CapacityInput n) :
    magnitudeBitLength (capacityIndexFraction (solve G).value).numerator≤
      multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (capacityIndexFraction (solve G).value).denominator≤
      multiplicityInputBits G.support+2 := by
  rw [solve_refines]
  exact general_index_fraction_bit_bounds G

/-- Conditional optimality is attached to the actual counted implementation,
not to a different specification or an assumed numeric formula. -/
theorem solve_index_of_matching_polytope {n : Nat} (G : CapacityInput n)
    (hpoly : ∀ P, prepareCapacityInput G=some P → MatchingPolytopeSufficiency P.graph) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (solve G).value)) := by
  rw [solve_refines]
  exact general_index_of_matching_polytope G hpoly

end GeneralIndexRAM
end Paper2
