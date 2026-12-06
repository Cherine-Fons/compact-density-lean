import Paper2.UnreducedParameters

/-! Explicit binary-length bounds along actual reset/reflection parameter runs.
The iteration count is an argument, not silently replaced by an unproved bound. -/
namespace Paper2

def parameterBitIncrement (Q : Nat) : Nat := (Q+1).log2+5

theorem parameter_multiplier_le_power (Q : Nat) :
    9*Q+9 ≤ 2 ^ parameterBitIncrement Q := by
  have ht : Q+1 < 2^((Q+1).log2+1) := Nat.lt_log2_self
  have hm := Nat.mul_le_mul_left 16 (Nat.le_of_lt ht)
  have he : 16*2^((Q+1).log2+1) = 2^parameterBitIncrement Q := by
    unfold parameterBitIncrement
    have hexp : (Q+1).log2+5 = 4+((Q+1).log2+1) := by omega
    calc
      16*2^((Q+1).log2+1) = 2^4*2^((Q+1).log2+1) := rfl
      _ = 2^(4+((Q+1).log2+1)) := (Nat.pow_add _ _ _).symm
      _ = 2^((Q+1).log2+5) := by rw [hexp]
  rw [he] at hm
  omega

inductive BranchParameterRun {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) : Nat → StoredParameter → Prop
  | initial (U : Shore n) (hU : BranchDomain G j U) :
      BranchParameterRun G ha j 0 (standardBranchParameter G ha j U hU)
  | reset {k : Nat} {p : StoredParameter} (previous : BranchParameterRun G ha j k p)
      (U : Shore n) (hU : BranchDomain G j U) :
      BranchParameterRun G ha j (k+1) (standardBranchParameter G ha j U hU)
  | reflect {k : Nat} {p : StoredParameter} (previous : BranchParameterRun G ha j k p)
      (U : Shore n) (hU : BranchDomain G j U) :
      BranchParameterRun G ha j (k+1)
        (reflectedParameter p (standardBranchParameter G ha j U hU))

/-- Each reflection adds one fixed input-size block to the exponent; a reset
returns to a standard point. No factor of two multiplies the old bit length. -/
theorem branch_parameter_run_height {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (k : Nat) (p : StoredParameter) (hr : BranchParameterRun G ha j k p) :
    parameterHeight p ≤ 2^((k+1)*parameterBitIncrement (totalMultiplicity G.support)) := by
  have hm := parameter_multiplier_le_power (totalMultiplicity G.support)
  induction hr with
  | initial U hU =>
    have hs := standard_branch_parameter_height G ha j U hU
    simp only [Nat.zero_add,Nat.one_mul]
    omega
  | @reset k p _ U hU ih =>
    have hs := standard_branch_parameter_height G ha j U hU
    have hpow : 2^parameterBitIncrement (totalMultiplicity G.support) ≤
        2^((k+1+1)*parameterBitIncrement (totalMultiplicity G.support)) :=
      Nat.pow_le_pow_right (by decide) (by
        have hx := Nat.mul_le_mul_right (parameterBitIncrement (totalMultiplicity G.support))
          (show 1 ≤ k+1+1 by omega)
        simpa only [Nat.one_mul] using hx)
    omega
  | @reflect k p _ U hU ih =>
    have hr := reflected_branch_height G ha j U hU p
    have hb := Nat.mul_le_mul hm ih
    have he : 2^parameterBitIncrement (totalMultiplicity G.support) *
        2^((k+1)*parameterBitIncrement (totalMultiplicity G.support)) =
        2^((k+1+1)*parameterBitIncrement (totalMultiplicity G.support)) := by
      rw [← Nat.pow_add]
      congr 1
      grind
    rw [he] at hb
    exact Nat.le_trans hr hb

theorem integer_bits_of_height_bound (p : StoredParameter) (L : Nat)
    (hb : parameterHeight p ≤ 2^L) :
    signedBitLength p.numerator ≤ L+2 ∧ magnitudeBitLength (p.denominator : Int) ≤ L+1 := by
  have hn : p.numerator.natAbs ≤ 2^L := by unfold parameterHeight at hb; omega
  have hd : p.denominator ≤ 2^L := by unfold parameterHeight at hb; omega
  have hlogn := log2_monotone_of_le hn
  have hlogd := log2_monotone_of_le hd
  rw [Nat.log2_two_pow] at hlogn hlogd
  change p.numerator.natAbs.log2+1+1 ≤ L+2 ∧ p.denominator.log2+1 ≤ L+1
  omega

theorem branch_parameter_run_bit_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (k : Nat) (p : StoredParameter) (hr : BranchParameterRun G ha j k p) :
    signedBitLength p.numerator ≤ (k+1)*parameterBitIncrement (totalMultiplicity G.support)+2 ∧
    magnitudeBitLength (p.denominator : Int) ≤
      (k+1)*parameterBitIncrement (totalMultiplicity G.support)+1 :=
  integer_bits_of_height_bound p _ (branch_parameter_run_height G ha j k p hr)

def multiplicityInputBits {n : Nat} (es : List (SupportEdge n)) : Nat :=
  (es.map (fun e => e.multiplicity.log2+1)).sum

theorem total_multiplicity_input_power {n : Nat} (es : List (SupportEdge n)) :
    totalMultiplicity es+1 ≤ 2^multiplicityInputBits es := by
  induction es with
  | nil => simp [totalMultiplicity,multiplicityInputBits]
  | cons e es ih =>
    have he : e.multiplicity+1 ≤ 2^(e.multiplicity.log2+1) := by
      have h : e.multiplicity < 2^(e.multiplicity.log2+1) := Nat.lt_log2_self
      omega
    have hm := Nat.mul_le_mul he ih
    have hs : e.multiplicity+totalMultiplicity es+1 ≤
        (e.multiplicity+1)*(totalMultiplicity es+1) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    simpa only [multiplicityInputBits,totalMultiplicity,List.map_cons,List.sum_cons,Nat.pow_add]
      using Nat.le_trans hs hm

theorem total_multiplicity_log_le_input_bits {n : Nat} (es : List (SupportEdge n)) :
    (totalMultiplicity es+1).log2 ≤ multiplicityInputBits es := by
  have h := log2_monotone_of_le (total_multiplicity_input_power es)
  simpa only [Nat.log2_two_pow] using h

theorem branch_parameter_input_bit_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (k : Nat) (p : StoredParameter) (hr : BranchParameterRun G ha j k p) :
    signedBitLength p.numerator ≤ (k+1)*(multiplicityInputBits G.support+5)+2 ∧
    magnitudeBitLength (p.denominator : Int) ≤ (k+1)*(multiplicityInputBits G.support+5)+1 := by
  have h := branch_parameter_run_bit_bound G ha j k p hr
  have hb := total_multiplicity_log_le_input_bits G.support
  have hm := Nat.mul_le_mul_left (k+1) (Nat.add_le_add_right hb 5)
  unfold parameterBitIncrement at h
  omega

end Paper2
