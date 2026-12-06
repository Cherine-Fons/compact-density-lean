import Paper2.OracleIntegerBounds

/-! Explicit bit bounds for cleared residual coefficients, routed capacities,
flows, residual capacities, and exact comparison products, in the iteration
index and the actual binary multiplicity input length. -/
namespace Paper2

theorem ten_data_factor_le_power (Q : Nat) :
    10*(Q+1) ≤ 2^parameterBitIncrement Q := by
  have ht : Q+1 < 2^((Q+1).log2+1) := Nat.lt_log2_self
  have hm := Nat.mul_le_mul_left 16 (Nat.le_of_lt ht)
  have he : 16*2^((Q+1).log2+1) = 2^parameterBitIncrement Q := by
    unfold parameterBitIncrement
    calc
      16*2^((Q+1).log2+1) = 2^4*2^((Q+1).log2+1) := rfl
      _ = 2^(4+((Q+1).log2+1)) := (Nat.pow_add _ _ _).symm
      _ = 2^((Q+1).log2+5) := by congr 1; omega
  rw [he] at hm
  omega

theorem oracle_budget_power_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (k : Nat) (p : StoredParameter) (hr : BranchParameterRun G ha j k p) :
    oracleIntegerBudget G p ≤
      2^((k+2)*parameterBitIncrement (totalMultiplicity G.support)) := by
  have hp := branch_parameter_run_height G ha j k p hr
  have hQ := ten_data_factor_le_power (totalMultiplicity G.support)
  have hm := Nat.mul_le_mul hp hQ
  have he : oracleIntegerBudget G p = parameterHeight p*(10*(totalMultiplicity G.support+1)) := by
    unfold oracleIntegerBudget
    grind
  rw [he]
  have hexp : (k+1)*parameterBitIncrement (totalMultiplicity G.support)+
      parameterBitIncrement (totalMultiplicity G.support) =
      (k+2)*parameterBitIncrement (totalMultiplicity G.support) := by grind
  simpa only [← Nat.pow_add,hexp] using hm

theorem signed_bits_of_natAbs_power_bound (z : Int) (L : Nat) (hz : z.natAbs ≤ 2^L) :
    signedBitLength z ≤ L+2 := by
  have h := log2_monotone_of_le hz
  rw [Nat.log2_two_pow] at h
  unfold signedBitLength magnitudeBitLength
  omega

theorem oracle_integer_bit_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (k : Nat) (p : StoredParameter) (hr : BranchParameterRun G ha j k p)
    (z : Int) (hz : z.natAbs ≤ oracleIntegerBudget G p) :
    signedBitLength z ≤ (k+2)*(multiplicityInputBits G.support+5)+2 := by
  have hb := signed_bits_of_natAbs_power_bound z _
    (Nat.le_trans hz (oracle_budget_power_bound G ha j k p hr))
  have hi := total_multiplicity_log_le_input_bits G.support
  have hm := Nat.mul_le_mul_left (k+2) (Nat.add_le_add_right hi 5)
  unfold parameterBitIncrement at hb
  omega

/-- Arbitrary exact integer comparison products add their input bit budgets. -/
theorem product_bit_bound (a b : Int) (L K : Nat)
    (ha : a.natAbs ≤ 2^L) (hb : b.natAbs ≤ 2^K) :
    signedBitLength (a*b) ≤ L+K+2 := by
  apply signed_bits_of_natAbs_power_bound
  rw [Int.natAbs_mul,Nat.pow_add]
  exact Nat.mul_le_mul ha hb

theorem comparison_difference_bit_bound (a b c d : Int) (L : Nat)
    (ha : a.natAbs ≤ 2^L) (hb : b.natAbs ≤ 2^L)
    (hc : c.natAbs ≤ 2^L) (hd : d.natAbs ≤ 2^L) :
    signedBitLength (a*b-c*d) ≤ 2*L+3 := by
  have hab := Nat.mul_le_mul ha hb
  have hcd := Nat.mul_le_mul hc hd
  have ht := Int.natAbs_sub_le (a*b) (c*d)
  rw [Int.natAbs_mul,Int.natAbs_mul] at ht
  have hp : (a*b-c*d).natAbs ≤ 2^(2*L+1) := by
    have he : 2^L*2^L+2^L*2^L = 2^(2*L+1) := by
      rw [← Nat.pow_add]
      have he' : L+L = 2*L := by omega
      rw [he',Nat.pow_succ]
      omega
    rw [← he]
    omega
  have hb' := signed_bits_of_natAbs_power_bound _ _ hp
  omega

end Paper2
