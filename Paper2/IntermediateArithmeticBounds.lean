import Paper2.StoredExecutionBounds
import Paper2.FlowRuntimeBounds

/-! Explicit bounds for multiplication operands, reflection products,
cut-recovery partial sums, and flow-update partial sums. These statements cover
the integers formed before cancellation as well as stored final values. -/
namespace Paper2

def reflectionIntermediates (current standard : StoredParameter) : List Int :=
  [2*standard.numerator,
   2*standard.numerator*(current.denominator : Int),
   current.numerator*(standard.denominator : Int),
   (reflectedParameter current standard).numerator,
   ((reflectedParameter current standard).denominator : Int)]

theorem reflection_intermediate_height (current standard : StoredParameter)
    (z : Int) (hz : z ∈ reflectionIntermediates current standard) :
    z.natAbs ≤ 3*parameterHeight standard*parameterHeight current := by
  have hS := parameter_height_positive standard
  have hP := parameter_height_positive current
  have hsa : standard.numerator.natAbs ≤ parameterHeight standard := by unfold parameterHeight; omega
  have hpa : current.numerator.natAbs ≤ parameterHeight current := by unfold parameterHeight; omega
  have hsb : standard.denominator ≤ parameterHeight standard := by unfold parameterHeight; omega
  have hpb : current.denominator ≤ parameterHeight current := by unfold parameterHeight; omega
  have hprod₁ := Nat.mul_le_mul hsa hpb
  have hprod₂ := Nat.mul_le_mul hpa hsb
  have hsingle := Nat.mul_le_mul_left (parameterHeight standard) (show 1 ≤ parameterHeight current by omega)
  have href := reflected_parameter_height current standard
  simp only [reflectionIntermediates,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · simp only [Int.natAbs_mul]
    change 2*standard.numerator.natAbs ≤ _
    simp only [Nat.mul_one] at hsingle
    simp only [Nat.mul_assoc]
    grind
  · simp only [Int.natAbs_mul,Int.natAbs_natCast]
    change 2*standard.numerator.natAbs*current.denominator ≤ _
    simp only [Nat.mul_assoc] at *
    omega
  · simp only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [Nat.mul_comm (parameterHeight current) (parameterHeight standard)] at hprod₂
    simp only [Nat.mul_assoc]
    omega
  · change max ((reflectedParameter current standard).numerator.natAbs+1)
      ((reflectedParameter current standard).denominator+1) ≤ _ at href
    omega
  · simp only [Int.natAbs_natCast]
    change max ((reflectedParameter current standard).numerator.natAbs+1)
      ((reflectedParameter current standard).denominator+1) ≤ _ at href
    omega

theorem reflection_intermediate_oracle_budget {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U)
    (p : StoredParameter) (z : Int)
    (hz : z ∈ reflectionIntermediates p (standardBranchParameter G ha j U hU)) :
    z.natAbs ≤ oracleIntegerBudget G p := by
  have hi := reflection_intermediate_height p (standardBranchParameter G ha j U hU) z hz
  have hs := standard_branch_parameter_height G ha j U hU
  have hm := Nat.mul_le_mul_right (parameterHeight p) (Nat.mul_le_mul_left 3 hs)
  have hp : 3*(3*totalMultiplicity G.support+3)*parameterHeight p ≤ oracleIntegerBudget G p := by
    unfold oracleIntegerBudget
    grind
  exact Nat.le_trans hi (Nat.le_trans hm hp)

theorem reflection_intermediate_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (k : Nat) (p : StoredParameter)
    (hr : BranchParameterRun G ha j k p) (U : Shore n) (hU : BranchDomain G j U)
    (z : Int) (hz : z ∈ reflectionIntermediates p (standardBranchParameter G ha j U hU)) :
    signedBitLength z ≤ (k+2)*(multiplicityInputBits G.support+5)+2 :=
  oracle_integer_bit_bound G ha j k p hr z
    (reflection_intermediate_oracle_budget G ha j U hU p z hz)

theorem cut_recovery_intermediate_bound (cut shift : Nat) (constant : Int) (K : Nat)
    (hc : cut ≤ K) (hs : shift ≤ K) (hb : constant.natAbs ≤ K) :
    ((cut : Int)-(shift : Int)).natAbs ≤ 2*K ∧
      ((cut : Int)-(shift : Int)+constant).natAbs ≤ 3*K := by
  have hsub := Int.natAbs_sub_le (cut : Int) (shift : Int)
  have hadd := Int.natAbs_add_le ((cut : Int)-(shift : Int)) constant
  simp only [Int.natAbs_natCast] at hsub
  omega

/-- A fixed factor in an intermediate magnitude adds only two binary bits. -/
theorem triple_oracle_budget_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (k : Nat) (p : StoredParameter)
    (hr : BranchParameterRun G ha j k p) (z : Int)
    (hz : z.natAbs ≤ 3*oracleIntegerBudget G p) :
    signedBitLength z ≤ (k+2)*(multiplicityInputBits G.support+5)+4 := by
  have hb := oracle_budget_power_bound G ha j k p hr
  have hm := Nat.mul_le_mul_left 3 hb
  have hf : 3*2^((k+2)*parameterBitIncrement (totalMultiplicity G.support)) ≤
      2^((k+2)*parameterBitIncrement (totalMultiplicity G.support)+2) := by
    rw [Nat.pow_add]
    have hp := Nat.mul_le_mul_left (2^((k+2)*parameterBitIncrement (totalMultiplicity G.support)))
      (show 3 ≤ 2^2 by decide)
    simpa only [Nat.mul_comm 3] using hp
  have bits := signed_bits_of_natAbs_power_bound z _ (Nat.le_trans hz (Nat.le_trans hm hf))
  have hl := total_multiplicity_log_le_input_bits G.support
  have hscale := Nat.mul_le_mul_left (k+2) (Nat.add_le_add_right hl 5)
  unfold parameterBitIncrement at bits
  omega

end Paper2
