import Paper2.CompactInputBitBound

/-! Coverage of every stored parameter and trial query in an actual execution.
This closes the distinction between parameters accepted as iterates, rejected
reflections, and parameters tested immediately before an exact zero exit. -/
namespace Paper2

def storedExecutionParameters (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    Nat → StoredParameter → BranchPoint G j → List StoredParameter
  | 0, p, _ => [p]
  | fuel+1, p, x => p ::
    (if clearedResidual G j p.numerator p.denominator x.val = 0 then [] else
      storedStepQueries engine G ha j hne p x ++
      match storedBranchStep engine G ha j hne p x with
      | .stop _ _ => []
      | .advance q y => storedExecutionParameters engine G ha j hne fuel q y)

theorem stored_execution_parameters_run (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel k : Nat) (p : StoredParameter) (x : BranchPoint G j)
    (hr : BranchParameterRun G ha j k p)
    (hx : Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) p.value x.val)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≤ 0)
    (q : StoredParameter) (hq : q ∈ storedExecutionParameters engine G ha j hne fuel p x) :
    ∃ l, l ≤ k+fuel ∧ BranchParameterRun G ha j l q := by
  induction fuel generalizing k p x with
  | zero =>
    have he : q = p := List.mem_singleton.mp hq
    subst q
    exact ⟨k,by omega,hr⟩
  | succ fuel ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨k,by omega,hr⟩
    · by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
      · simp only [hz,ite_true,List.not_mem_nil] at hq
      · rw [ite_eq_right hz] at hq
        rcases List.mem_append.mp hq with hs | ht
        · exact ⟨k+1,by omega,stored_step_queries_run engine G ha j hne k p x hr q hs⟩
        · have hnt : StoredNonterminal G j p x := by
            refine ⟨hx,?_⟩
            have hnz : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≠ 0 :=
              fun h => hz ((cleared_residual_zero_iff G j p x.val).mpr h)
            grind
          have hc := stored_branch_step_correct engine G ha j hne p x hnt
          cases hs : storedBranchStep engine G ha j hne p x with
          | stop r y => simp only [hs,List.not_mem_nil] at ht
          | advance r y =>
            rw [hs] at hc
            rw [hs] at ht
            have hr' := stored_step_parameter_run engine G ha j hne k p r x y hr hnt hs
            obtain ⟨l,hl,hrl⟩ := ih (k+1) r y hr' hc.1.1 (Rat.le_of_lt hc.1.2) ht
            exact ⟨l,by omega,hrl⟩

theorem all_execution_parameter_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (U : Shore n) (hU : BranchDomain G j U)
    (q : StoredParameter)
    (hq : q ∈ storedExecutionParameters engine G ha j hne (strongBranchFuel G)
      (standardBranchParameter G ha j U hU)
      (certifiedBranchOracle engine G ha j hne (standardBranchParameter G ha j U hU))) :
    signedBitLength q.numerator ≤ strongBranchIntegerBits G ∧
      magnitudeBitLength (q.denominator : Int) ≤ strongBranchIntegerBits G := by
  obtain ⟨l,hl,hr⟩ := stored_execution_parameters_run engine G ha j hne (strongBranchFuel G) 0
    (standardBranchParameter G ha j U hU) _ (.initial U hU)
    (certified_branch_oracle_minimizes engine G ha j hne _)
    (stored_branch_initial_nonpositive engine G ha j hne ⟨U,hU⟩) q hq
  have hb := branch_parameter_input_bit_bound G ha j l q hr
  have hm := Nat.mul_le_mul_right (multiplicityInputBits G.support+5)
    (show l+1 ≤ strongBranchFuel G+2 by omega)
  unfold strongBranchIntegerBits
  omega

theorem all_execution_intermediate_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (U : Shore n) (hU : BranchDomain G j U)
    (q : StoredParameter)
    (hq : q ∈ storedExecutionParameters engine G ha j hne (strongBranchFuel G)
      (standardBranchParameter G ha j U hU)
      (certifiedBranchOracle engine G ha j hne (standardBranchParameter G ha j U hU)))
    (z : Int) (hz : z.natAbs ≤ 3*oracleIntegerBudget G q) :
    signedBitLength z ≤ strongBranchIntegerBits G := by
  obtain ⟨l,hl,hr⟩ := stored_execution_parameters_run engine G ha j hne (strongBranchFuel G) 0
    (standardBranchParameter G ha j U hU) _ (.initial U hU)
    (certified_branch_oracle_minimizes engine G ha j hne _)
    (stored_branch_initial_nonpositive engine G ha j hne ⟨U,hU⟩) q hq
  have hb := triple_oracle_budget_bit_bound G ha j l q hr z hz
  have hm := Nat.mul_le_mul_right (multiplicityInputBits G.support+5)
    (show l+2 ≤ strongBranchFuel G+2 by omega)
  unfold strongBranchIntegerBits
  omega

/-- The initial zero query is also small, even when the branch is empty. -/
theorem zero_query_intermediate_bits {n : Nat} (G : CompactInstance n)
    (z : Int) (hz : z.natAbs ≤ 3*oracleIntegerBudget G zeroStoredParameter) :
    signedBitLength z ≤ multiplicityInputBits G.support+8 := by
  have hi := total_multiplicity_input_power G.support
  have hm := Nat.mul_le_mul_left 64 hi
  have hp : 3*oracleIntegerBudget G zeroStoredParameter ≤ 64*(totalMultiplicity G.support+1) := by
    change 3*(10*2*(totalMultiplicity G.support+1)) ≤ _
    omega
  have he : 64*2^multiplicityInputBits G.support = 2^(multiplicityInputBits G.support+6) := by
    rw [Nat.pow_add]
    simp [Nat.mul_comm]
  rw [he] at hm
  have hb := signed_bits_of_natAbs_power_bound z _ (Nat.le_trans hz (Nat.le_trans hp hm))
  omega

theorem zero_query_within_branch_bit_budget {n : Nat} (G : CompactInstance n)
    (z : Int) (hz : z.natAbs ≤ 3*oracleIntegerBudget G zeroStoredParameter) :
    signedBitLength z ≤ strongBranchIntegerBits G := by
  have hb := zero_query_intermediate_bits G z hz
  have hm := Nat.mul_le_mul_right (multiplicityInputBits G.support+5)
    (show 1 ≤ strongBranchFuel G+2 by omega)
  unfold strongBranchIntegerBits
  simp only [Nat.one_mul] at hm
  omega

end Paper2
