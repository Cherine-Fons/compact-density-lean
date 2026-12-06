import Paper2.ManuscriptBitMeasure
import Paper2.ConstructionArithmeticBounds

/-!
Appendix A has only the initial shifted ratio and subsequent standard ratios.
Consequently its parameter and oracle-integer bounds do not depend on how many
iterations are executed. These lemmas isolate that numerical fact before the
actual standard-loop trace is connected in StandardOracleBits.
-/
namespace Paper2

/-- Uniform bound covering both the initial shifted pair and every later ratio. -/
def standardParameterHeightBound {n : Nat} (G : CompactInstance n) : Nat :=
  5 * totalMultiplicity G.support + 4

/-- Signed bits for every named oracle integer within the proved triple budget. -/
def standardOracleIntegerBits {n : Nat} (G : CompactInstance n) : Nat :=
  2 * multiplicityInputBits G.support + 10

theorem standard_parameter_height_bound_power {n : Nat} (G : CompactInstance n) :
    standardParameterHeightBound G ≤ 2 ^ (multiplicityInputBits G.support + 3) := by
  have h := Nat.mul_le_mul_left 8 (total_multiplicity_input_power G.support)
  have he : 8 * 2 ^ multiplicityInputBits G.support =
      2 ^ (multiplicityInputBits G.support + 3) := by
    rw [Nat.pow_add]
    omega
  rw [he] at h
  unfold standardParameterHeightBound
  omega

theorem standard_parameter_bits_of_height {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G) :
    signedBitLength p.numerator ≤ multiplicityInputBits G.support + 5 ∧
    magnitudeBitLength (p.denominator : Int) ≤ multiplicityInputBits G.support + 4 := by
  exact integer_bits_of_height_bound p (multiplicityInputBits G.support + 3)
    (Nat.le_trans hp (standard_parameter_height_bound_power G))

theorem standard_reset_parameter_height {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    parameterHeight (standardBranchParameter G ha j U hU) ≤ standardParameterHeightBound G := by
  have h := standard_branch_parameter_height G ha j U hU
  unfold standardParameterHeightBound
  omega

/-- A common zero parameter is covered even if the branch domain is empty. -/
theorem standard_zero_parameter_height {n : Nat} (G : CompactInstance n) :
    parameterHeight zeroStoredParameter ≤ standardParameterHeightBound G := by
  change max (0 + 1) (1 + 1) ≤ 5 * totalMultiplicity G.support + 4
  omega

theorem standard_triple_oracle_budget_power {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G) :
    3 * oracleIntegerBudget G p ≤ 2 ^ (2 * multiplicityInputBits G.support + 8) := by
  have hheight := Nat.le_trans hp (standard_parameter_height_bound_power G)
  have hQ := total_multiplicity_input_power G.support
  have hproduct := Nat.mul_le_mul hheight hQ
  have hscaled := Nat.mul_le_mul_left 32 hproduct
  have he : 32 * (2 ^ (multiplicityInputBits G.support + 3) *
      2 ^ multiplicityInputBits G.support) =
      2 ^ (2 * multiplicityInputBits G.support + 8) := by
    rw [← Nat.pow_add]
    change 2 ^ 5 * 2 ^ (multiplicityInputBits G.support + 3 +
      multiplicityInputBits G.support) = _
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [he] at hscaled
  have hsmall : 3 * oracleIntegerBudget G p ≤
      32 * (parameterHeight p * (totalMultiplicity G.support + 1)) := by
    unfold oracleIntegerBudget
    simp only [Nat.mul_assoc]
    omega
  exact Nat.le_trans hsmall hscaled

/-- Covers all proved integer classes, including arithmetic before cancellation. -/
theorem standard_oracle_integer_bits_of_height {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (z : Int) (hz : z.natAbs ≤ 3 * oracleIntegerBudget G p) :
    signedBitLength z ≤ standardOracleIntegerBits G := by
  have h := signed_bits_of_natAbs_power_bound z
    (2 * multiplicityInputBits G.support + 8)
    (Nat.le_trans hz (standard_triple_oracle_budget_power G p hp))
  exact h

theorem standard_oracle_integer_bits_graph_data {n : Nat} (G : CompactInstance n) :
    standardOracleIntegerBits G ≤ 2 * roundedGraphDataSize G + 10 := by
  unfold standardOracleIntegerBits roundedGraphDataSize
  omega

theorem standard_parameter_graph_data_bits {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G) :
    signedBitLength p.numerator ≤ roundedGraphDataSize G + 5 ∧
    magnitudeBitLength (p.denominator : Int) ≤ roundedGraphDataSize G + 4 := by
  have h := standard_parameter_bits_of_height G p hp
  unfold roundedGraphDataSize
  omega

theorem standard_oracle_guarded_graph_data_bits {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (z : Int) (hz : z.natAbs ≤ 3 * oracleIntegerBudget G p) :
    signedBitLength z ≤ 2 * roundedGraphDataSize G + 10 :=
  Nat.le_trans (standard_oracle_integer_bits_of_height G p hp z hz)
    (standard_oracle_integer_bits_graph_data G)

/-- Uniform explicit bounds on coefficient, shift, constant, and cleared residual. -/
theorem standard_residual_network_integer_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (p : StoredParameter)
    (hp : parameterHeight p ≤ standardParameterHeightBound G) :
    (∀ v, signedBitLength (clearedResidualCoefficient G j p.numerator p.denominator v) ≤
      standardOracleIntegerBits G) ∧
    signedBitLength (clearedNegativeShift G j p.numerator p.denominator : Int) ≤
      standardOracleIntegerBits G ∧
    signedBitLength (clearedResidualConstant j p.numerator p.denominator) ≤
      standardOracleIntegerBits G ∧
    (∀ U, BranchDomain G j U → signedBitLength
      (clearedResidual G j p.numerator p.denominator U) ≤ standardOracleIntegerBits G) := by
  have h := oracle_integer_budget_bounds G ha j p
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    apply standard_oracle_integer_bits_of_height G p hp
    have hb := h.1 v
    omega
  · apply standard_oracle_integer_bits_of_height G p hp
    have hb := h.2.1
    simpa only [Int.natAbs_natCast] using (show clearedNegativeShift G j p.numerator p.denominator ≤
      3 * oracleIntegerBudget G p by omega)
  · apply standard_oracle_integer_bits_of_height G p hp
    have hb := h.2.2.1
    omega
  · intro U hU
    apply standard_oracle_integer_bits_of_height G p hp
    have hb := h.2.2.2.2 U hU
    omega

theorem standard_coefficient_construction_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (p : StoredParameter)
    (hp : parameterHeight p ≤ standardParameterHeightBound G) (v : Fin n)
    (z : Int) (hz : z ∈ coefficientConstructionIntermediates G p v) :
    signedBitLength z ≤ standardOracleIntegerBits G := by
  apply standard_oracle_integer_bits_of_height G p hp
  have hb := coefficient_construction_intermediate_bound G ha p v z hz
  omega

theorem standard_residual_product_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (p : StoredParameter)
    (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (U : Shore n) (hU : BranchDomain G j U) :
    signedBitLength ((p.denominator : Int) * branchC G j U) ≤ standardOracleIntegerBits G ∧
    signedBitLength (p.numerator * branchH G j U) ≤ standardOracleIntegerBits G := by
  have h := residual_product_magnitude_bounds G ha j p U hU
  constructor
  · apply standard_oracle_integer_bits_of_height G p hp
    omega
  · apply standard_oracle_integer_bits_of_height G p hp
    omega

/-- Partial sums of coefficients, shifts and directed capacities remain bounded. -/
theorem standard_construction_prefix_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (p : StoredParameter)
    (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (F : AtomicDescriptor n) (k : Nat) :
    signedBitLength ((((List.finRange n).take k).map
      (clearedResidualCoefficient G j p.numerator p.denominator)).sum) ≤
      standardOracleIntegerBits G ∧
    signedBitLength (((((List.finRange n).map (fun v =>
      if clearedResidualCoefficient G j p.numerator p.denominator v < 0 then
        (clearedResidualCoefficient G j p.numerator p.denominator v).natAbs else 0)).take k).sum : Nat) : Int) ≤
      standardOracleIntegerBits G ∧
    signedBitLength (((((Cut.directedImage
      (encodedAtomicNetwork G j p.numerator p.denominator F)).map Flow.Arc.capacity).take k).sum : Nat) : Int) ≤
      standardOracleIntegerBits G := by
  refine ⟨?_,?_,?_⟩
  · apply standard_oracle_integer_bits_of_height G p hp
    have h := coefficient_prefix_magnitude_bound G ha j p k
    omega
  · apply standard_oracle_integer_bits_of_height G p hp
    simp only [Int.natAbs_natCast]
    have h := negative_shift_prefix_bound G ha j p k
    omega
  · apply standard_oracle_integer_bits_of_height G p hp
    simp only [Int.natAbs_natCast]
    have h := atomic_capacity_prefix_bound G ha j p F k
    omega

theorem standard_support_capacity_product_bits {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (e : SupportEdge n) (he : e ∈ G.support) :
    signedBitLength ((p.denominator * e.multiplicity : Nat) : Int) ≤
      standardOracleIntegerBits G := by
  apply standard_oracle_integer_bits_of_height G p hp
  simp only [Int.natAbs_natCast]
  have h := support_capacity_product_bound G p e he
  omega

theorem standard_branch_construction_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (z : Int)
    (hz : z ∈ branchConstructionIntermediates G U) :
    signedBitLength z ≤ standardOracleIntegerBits G := by
  have h := branch_construction_intermediate_bits G ha U z hz
  unfold standardOracleIntegerBits
  omega

end Paper2
