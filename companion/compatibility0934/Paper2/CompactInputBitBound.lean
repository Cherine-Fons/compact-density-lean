import Paper2.StrongBranchComplexity
import Paper2.OutputBitBounds

/-! An explicit structural-plus-binary input measure and a coarse polynomial
majorant for the sharper additive iteration-by-label bound. No graph expansion
or arithmetic proportional to the numerical multiplicities is involved. -/
namespace Paper2

def capacityInputBits {n : Nat} (G : CompactInstance n) : Nat :=
  ((List.finRange n).map (fun v => (G.capacity v).log2+1)).sum

def compactInputSize {n : Nat} (G : CompactInstance n) : Nat :=
  incidenceDimension G + multiplicityInputBits G.support + capacityInputBits G +
    2*G.support.length*((n+1).log2+1)

theorem compact_input_dominates_dimension {n : Nat} (G : CompactInstance n) :
    incidenceDimension G ≤ compactInputSize G := by unfold compactInputSize; omega

theorem compact_input_dominates_multiplicity_bits {n : Nat} (G : CompactInstance n) :
    multiplicityInputBits G.support ≤ compactInputSize G := by unfold compactInputSize; omega

/-- A coarse quadratic bound is convenient when stating a plain polynomial
binary-length theorem; the solver itself retains the sharper logarithmic fuel. -/
theorem strong_branch_fuel_quadratic {n : Nat} (G : CompactInstance n) :
    strongBranchFuel G ≤ 20*(incidenceDimension G+1)^2 := by
  have hl := Nat.log2_le_self (9*incidenceDimension G)
  have hm := Nat.mul_le_mul_left (2*(incidenceDimension G+1)) (Nat.add_le_add_right hl 1)
  rw [strong_branch_fuel_formula]
  have hp : 2*(incidenceDimension G+1)*(9*incidenceDimension G+1)+1 ≤
      20*(incidenceDimension G+1)^2 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    grind
  omega

theorem strong_branch_integer_bits_polynomial {n : Nat} (G : CompactInstance n) :
    strongBranchIntegerBits G ≤ 32*(compactInputSize G+5)^3 := by
  have hf := strong_branch_fuel_quadratic G
  have hM := compact_input_dominates_dimension G
  have hI := compact_input_dominates_multiplicity_bits G
  have hbase : incidenceDimension G+1 ≤ compactInputSize G+5 := by omega
  have hsq := Nat.pow_le_pow_left hbase 2
  have hsqpos : 1 ≤ (compactInputSize G+5)^2 := by
    exact Nat.one_le_pow _ _ (by omega)
  have hf' : strongBranchFuel G+2 ≤ 22*(compactInputSize G+5)^2 := by
    have hm := Nat.mul_le_mul_left 20 hsq
    omega
  have hi' : multiplicityInputBits G.support+5 ≤ compactInputSize G+5 := by omega
  have hp := Nat.mul_le_mul hf' hi'
  have hpow : 22*(compactInputSize G+5)^2*(compactInputSize G+5) =
      22*(compactInputSize G+5)^3 := by rw [Nat.pow_succ]; grind
  rw [hpow] at hp
  have hcube : 1 ≤ (compactInputSize G+5)^3 := Nat.one_le_pow _ _ (by omega)
  unfold strongBranchIntegerBits
  omega

/-- Query-by-query instantiation of the full polynomial intermediate bound. -/
theorem strong_branch_query_polynomial_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (U : Shore n) (hU : BranchDomain G j U)
    (q : StoredParameter)
    (hq : q ∈ storedLoopQueries engine G ha j hne (strongBranchFuel G)
      (standardBranchParameter G ha j U hU)
      (certifiedBranchOracle engine G ha j hne (standardBranchParameter G ha j U hU)))
    (z : Int) (hz : z.natAbs ≤ 3*oracleIntegerBudget G q) :
    signedBitLength z ≤ 32*(compactInputSize G+5)^3 :=
  Nat.le_trans (strong_branch_query_integer_bits engine G ha j hne U hU q hq z hz)
    (strong_branch_integer_bits_polynomial G)

end Paper2
