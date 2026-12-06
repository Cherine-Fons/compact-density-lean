import Paper2.BranchTransformations
import Paper2.ActiveEmpty

/-!
Uniform graph and branch bounds from actual compact data. Integer numerator and
positive denominator pairs are kept unreduced. The final binary-length bounds
use an explicit magnitude-bit function, not a claim about all later iterates.
-/

namespace Paper2

open scoped Rat

/-- Internal copies are a subcollection of all support copies. -/
theorem internal_multiplicity_le_total {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) : internalMultiplicity es U ≤ totalMultiplicity es := by
  have h := internal_plus_boundary_le_total es U
  omega

/-- Crossing copies are a subcollection of all support copies. -/
theorem boundary_multiplicity_le_total {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) : boundaryMultiplicity es U ≤ totalMultiplicity es := by
  have h := internal_plus_boundary_le_total es U
  omega

/-- The actual sum of selected vertex degrees is at most twice total multiplicity. -/
theorem shore_degree_le_twice_total {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) : shoreDegreeSum es U ≤ 2 * totalMultiplicity es := by
  have h := internal_plus_boundary_le_total es U
  have hd := shore_degree_identity es U
  omega

/-- All the manuscript's shared shore-size inequalities. -/
theorem active_shore_size_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) :
    internalMultiplicity G.support U ≤ totalMultiplicity G.support ∧
    boundaryMultiplicity G.support U ≤ totalMultiplicity G.support ∧
    shoreCapacity G U ≤ shoreDegreeSum G.support U ∧
    shoreDegreeSum G.support U ≤ 2 * totalMultiplicity G.support := by
  exact ⟨internal_multiplicity_le_total _ _, boundary_multiplicity_le_total _ _,
    active_shore_capacity_le_degree G ha U, shore_degree_le_twice_total _ _⟩

/-- Signed branch notation inherits the actual graph bounds. -/
theorem active_branch_size_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) :
    0 ≤ branchB G U ∧ branchB G U ≤ (totalMultiplicity G.support : Int) ∧
    0 ≤ branchS G U ∧ branchS G U ≤ branchD G U ∧
    branchD G U ≤ 2 * (totalMultiplicity G.support : Int) := by
  have h := active_shore_size_bounds G ha U
  unfold branchB branchS branchD
  omega

/-- A magnitude bound expressed by its two signed inequalities. -/
theorem natAbs_le_of_int_bounds (z : Int) (K : Nat)
    (hlo : -(K : Int) ≤ z) (hhi : z ≤ (K : Int)) : z.natAbs ≤ K := by
  omega

/-- The numerator estimate holds on every shore, not just its branch domain. -/
theorem branch_c_natAbs_le {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) :
    (branchC G j U).natAbs ≤ 3 * totalMultiplicity G.support + 2 := by
  have h := active_branch_size_bounds G ha U
  apply natAbs_le_of_int_bounds
  · cases j <;> simp only [branchC] <;> omega
  · cases j <;> simp only [branchC] <;> omega

/-- Every domain denominator is a positive integer of uniformly bounded size. -/
theorem branch_h_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    1 ≤ branchH G j U ∧ branchH G j U ≤ 2 * (totalMultiplicity G.support : Int) + 1 := by
  have h := active_branch_size_bounds G ha U
  have hp := branch_denominator_pos G ha j U hU
  constructor
  · omega
  · cases j <;> simp only [branchH] <;> omega

theorem branch_h_natAbs_le {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    (branchH G j U).natAbs ≤ 2 * totalMultiplicity G.support + 1 := by
  have h := branch_h_bounds G ha j U hU
  apply natAbs_le_of_int_bounds <;> omega

/-- The standard alternative's shifted numerator is bounded without gcd reduction. -/
theorem shifted_branch_numerator_natAbs_le {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    (branchC G j U + branchH G j U).natAbs ≤ 5 * totalMultiplicity G.support + 3 := by
  have hc := branch_c_natAbs_le G ha j U
  have hh := branch_h_natAbs_le G ha j U hU
  have hs := Int.natAbs_add_le (branchC G j U) (branchH G j U)
  omega

/-- The shifted standard parameter is represented by the unreduced pair (C+H,H). -/
theorem shifted_standard_point_representation {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    (branchC G j U + branchH G j U) /. branchH G j U = branchRatio G j U + 1 := by
  have hh : branchH G j U ≠ 0 := Int.ne_of_gt (branch_denominator_pos G ha j U hU)
  have hone : (1 : Rat) = 1 /. (1 : Int) := rfl
  rw [branchRatio, hone, Rat.divInt_add_divInt _ _ hh (by decide)]
  simp

/-- Number of magnitude bits, with zero represented by the single bit 0. -/
def magnitudeBitLength (z : Int) : Nat := z.natAbs.log2 + 1

/-- One additional sign bit is sufficient for the signed integer representation. -/
def signedBitLength (z : Int) : Nat := magnitudeBitLength z + 1

/-- The stated magnitude length really suffices to bound the integer's magnitude. -/
theorem magnitude_lt_two_pow_bitLength (z : Int) :
    z.natAbs < 2 ^ magnitudeBitLength z := Nat.lt_log2_self

theorem log2_monotone_of_le {a b : Nat} (hab : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans (Nat.log2_self_le ha) hab)

private theorem log2_four_mul (x : Nat) (hx : x ≠ 0) :
    (4 * x).log2 = x.log2 + 2 := by
  have ht : 2 * x ≠ 0 := by omega
  have he : 4 * x = 2 * (2 * x) := by omega
  rw [he, Nat.log2_two_mul ht, Nat.log2_two_mul hx]

private theorem log2_eight_mul (x : Nat) (hx : x ≠ 0) :
    (8 * x).log2 = x.log2 + 3 := by
  have ht : 4 * x ≠ 0 := by omega
  have he : 8 * x = 2 * (4 * x) := by omega
  rw [he, Nat.log2_two_mul ht, log2_four_mul x hx]

/-- A standard numerator needs at most log2(Q+1)+3 magnitude bits. -/
theorem standard_numerator_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) :
    magnitudeBitLength (branchC G j U) ≤ (totalMultiplicity G.support + 1).log2 + 3 := by
  have hc := branch_c_natAbs_le G ha j U
  have hlog := log2_monotone_of_le (show (branchC G j U).natAbs ≤
      4 * (totalMultiplicity G.support + 1) by omega)
  rw [log2_four_mul _ (by omega)] at hlog
  unfold magnitudeBitLength
  omega

/-- A standard denominator needs at most log2(Q+1)+2 magnitude bits. -/
theorem standard_denominator_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    magnitudeBitLength (branchH G j U) ≤ (totalMultiplicity G.support + 1).log2 + 2 := by
  have hh := branch_h_natAbs_le G ha j U hU
  have hlog := log2_monotone_of_le (show (branchH G j U).natAbs ≤
      2 * (totalMultiplicity G.support + 1) by omega)
  rw [Nat.log2_two_mul (by omega)] at hlog
  unfold magnitudeBitLength
  omega

/-- The stored numerator C+H of the shifted standard point has the same logarithmic scale. -/
theorem shifted_numerator_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    magnitudeBitLength (branchC G j U + branchH G j U) ≤
      (totalMultiplicity G.support + 1).log2 + 4 := by
  have hh := shifted_branch_numerator_natAbs_le G ha j U hU
  have hlog := log2_monotone_of_le (show (branchC G j U + branchH G j U).natAbs ≤
      8 * (totalMultiplicity G.support + 1) by omega)
  rw [log2_eight_mul _ (by omega)] at hlog
  unfold magnitudeBitLength
  omega

end Paper2
