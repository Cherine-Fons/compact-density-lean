import Paper2.CompleteBranchBitBounds

/-! Integer binary-length counterpart of the manuscript's graph-data measure.
Rounding the base-two logarithms changes only absolute constants. The theorem
below gives the explicit comparison between the two formal encoding measures. -/
namespace Paper2

def roundedGraphDataSize {n : Nat} (G : CompactInstance n) : Nat :=
  (n+G.support.length)*((n+1).log2+1)+multiplicityInputBits G.support+capacityInputBits G

theorem compact_input_size_le_graph_data {n : Nat} (G : CompactInstance n) :
    compactInputSize G ≤ 3*roundedGraphDataSize G+1 := by
  have h₁ := Nat.mul_le_mul_left (n+G.support.length) (show 1 ≤ (n+1).log2+1 by omega)
  have h₂ := Nat.mul_le_mul_right ((n+1).log2+1) (show G.support.length ≤ n+G.support.length by omega)
  simp only [Nat.mul_one] at h₁
  unfold compactInputSize incidenceDimension roundedGraphDataSize
  simp only [Nat.mul_assoc] at *
  omega

theorem strong_branch_graph_data_bit_bound {n : Nat} (G : CompactInstance n) :
    strongBranchIntegerBits G ≤ 864*(roundedGraphDataSize G+2)^3 := by
  have hb := strong_branch_integer_bits_polynomial G
  have hi := compact_input_size_le_graph_data G
  have hp := Nat.pow_le_pow_left (show compactInputSize G+5 ≤ 3*(roundedGraphDataSize G+2) by omega) 3
  have hm := Nat.mul_le_mul_left 32 hp
  have he : 32*(3*(roundedGraphDataSize G+2))^3 = 864*(roundedGraphDataSize G+2)^3 := by
    rw [Nat.mul_pow]
    grind
  rw [he] at hm
  exact Nat.le_trans hb hm

theorem all_execution_graph_data_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (U : Shore n) (hU : BranchDomain G j U)
    (q : StoredParameter)
    (hq : q ∈ storedExecutionParameters engine G ha j hne (strongBranchFuel G)
      (standardBranchParameter G ha j U hU)
      (certifiedBranchOracle engine G ha j hne (standardBranchParameter G ha j U hU)))
    (z : Int) (hz : z.natAbs ≤ 3*oracleIntegerBudget G q) :
    signedBitLength z ≤ 864*(roundedGraphDataSize G+2)^3 :=
  Nat.le_trans (all_execution_intermediate_bits engine G ha j hne U hU q hq z hz)
    (strong_branch_graph_data_bit_bound G)

end Paper2
