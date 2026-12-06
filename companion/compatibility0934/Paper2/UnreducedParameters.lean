import Paper2.BranchSizeBounds

/-! Positive-denominator integer pairs for all stored and reflected parameters.
The representation performs no gcd reduction. Rat is used only as its semantics. -/
namespace Paper2

open scoped Rat

structure StoredParameter where
  numerator : Int
  denominator : Nat
  denominator_pos : 0 < denominator

def StoredParameter.value (p : StoredParameter) : Rat := p.numerator /. (p.denominator : Int)

def reflectedParameter (current standard : StoredParameter) : StoredParameter where
  numerator := 2*standard.numerator*(current.denominator : Int) -
    current.numerator*(standard.denominator : Int)
  denominator := standard.denominator*current.denominator
  denominator_pos := Nat.mul_pos standard.denominator_pos current.denominator_pos

theorem stored_parameter_denominator_nonzero (p : StoredParameter) : (p.denominator : Int) ≠ 0 := by
  have := p.denominator_pos
  omega

theorem reflected_parameter_value (current standard : StoredParameter) :
    (reflectedParameter current standard).value = 2*standard.value-current.value := by
  have hc := stored_parameter_denominator_nonzero current
  have hs := stored_parameter_denominator_nonzero standard
  have htwo : (2 : Rat) = 2 /. (1 : Int) := rfl
  unfold StoredParameter.value
  rw [htwo,Rat.divInt_mul_divInt]
  simp only [Int.one_mul]
  rw [Rat.divInt_sub_divInt _ _ hs hc]
  simp [reflectedParameter,Int.natCast_mul]

def standardBranchParameter {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) : StoredParameter where
  numerator := branchC G j U
  denominator := (branchH G j U).toNat
  denominator_pos := by have := branch_denominator_pos G ha j U hU; omega

theorem standard_branch_parameter_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    (standardBranchParameter G ha j U hU).value = branchRatio G j U := by
  have hp := branch_denominator_pos G ha j U hU
  unfold standardBranchParameter StoredParameter.value branchRatio
  rw [Int.toNat_of_nonneg (by omega)]

def parameterHeight (p : StoredParameter) : Nat := max (p.numerator.natAbs+1) (p.denominator+1)

theorem parameter_height_positive (p : StoredParameter) : 0 < parameterHeight p := by
  unfold parameterHeight
  omega

theorem standard_branch_parameter_height {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    parameterHeight (standardBranchParameter G ha j U hU) ≤ 3*totalMultiplicity G.support+3 := by
  have hc := branch_c_natAbs_le G ha j U
  have hh := branch_h_bounds G ha j U hU
  change max ((branchC G j U).natAbs+1) ((branchH G j U).toNat+1) ≤ _
  omega

theorem reflected_parameter_height (current standard : StoredParameter) :
    parameterHeight (reflectedParameter current standard) ≤
      3*parameterHeight standard*parameterHeight current := by
  have ht := Int.natAbs_sub_le
    (2*standard.numerator*(current.denominator : Int))
    (current.numerator*(standard.denominator : Int))
  simp only [Int.natAbs_mul] at ht
  change (2*standard.numerator*(current.denominator : Int) -
    current.numerator*(standard.denominator : Int)).natAbs ≤
      2*standard.numerator.natAbs*current.denominator +
        current.numerator.natAbs*standard.denominator at ht
  have h₁ : (standard.numerator.natAbs+1)*(current.denominator+1) ≤
      parameterHeight standard*parameterHeight current :=
    Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h₂ : (current.numerator.natAbs+1)*(standard.denominator+1) ≤
      parameterHeight current*parameterHeight standard :=
    Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h₃ : (standard.denominator+1)*(current.denominator+1) ≤
      parameterHeight standard*parameterHeight current :=
    Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  change max ((2*standard.numerator*(current.denominator : Int) -
    current.numerator*(standard.denominator : Int)).natAbs+1)
    (standard.denominator*current.denominator+1) ≤ _
  apply Nat.max_le.mpr
  constructor
  · simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h₁ h₂
    rw [Nat.mul_comm (parameterHeight current) (parameterHeight standard)] at h₂
    simp only [Nat.mul_assoc] at *
    omega
  · simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h₃
    simp only [Nat.mul_assoc]
    omega

/-- The repaired manuscript recurrence is additive after taking binary logs. -/
theorem reflected_branch_height {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) (p : StoredParameter) :
    parameterHeight (reflectedParameter p (standardBranchParameter G ha j U hU)) ≤
      (9*totalMultiplicity G.support+9)*parameterHeight p := by
  have hr := reflected_parameter_height p (standardBranchParameter G ha j U hU)
  have hs := standard_branch_parameter_height G ha j U hU
  have hm := Nat.mul_le_mul_right (parameterHeight p) (Nat.mul_le_mul_left 3 hs)
  have he : 3*(3*totalMultiplicity G.support+3) = 9*totalMultiplicity G.support+9 := by omega
  rw [he] at hm
  exact Nat.le_trans hr hm

end Paper2
