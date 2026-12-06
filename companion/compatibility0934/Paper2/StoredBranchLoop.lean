import Paper2.StoredBranchIteration

/-! Integer-pair branch execution with explicit fuel, exact zero exits, and
finite termination. Strong support-dimensional fuel is a separate theorem. -/
namespace Paper2

def storedBranchLoop (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    Nat → StoredParameter → BranchPoint G j → Option (StoredParameter × BranchPoint G j)
  | 0, _, _ => none
  | fuel+1, p, x =>
    if clearedResidual G j p.numerator p.denominator x.val = 0 then some (p,x) else
      match storedBranchStep engine G ha j hne p x with
      | .stop q y => some (q,y)
      | .advance q y => storedBranchLoop engine G ha j hne fuel q y

theorem stored_branch_loop_terminates (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) (x : BranchPoint G j)
    (hx : Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) p.value x.val)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≤ 0)
    (hrank : Fractional.denominatorRank (branchShores G j) (rationalBranchH G j) x.val < fuel) :
    ∃ out, storedBranchLoop engine G ha j hne fuel p x = some out ∧
      Fractional.OptimalRatio (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
        out.1.value out.2.val := by
  induction fuel generalizing p x with
  | zero => omega
  | succ fuel ih =>
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · refine ⟨(p,x),by simp [storedBranchLoop,hz],?_⟩
      exact (Fractional.zero_residual_iff_optimal _ _ _
        (branch_positive_rational_denominators G ha j) p.value x.val hx).mp
          ((cleared_residual_zero_iff G j p x.val).mp hz)
    · have hnt : StoredNonterminal G j p x := by
        refine ⟨hx,?_⟩
        have hz' : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≠ 0 :=
          fun h => hz ((cleared_residual_zero_iff G j p x.val).mpr h)
        grind
      have hc := stored_branch_step_correct engine G ha j hne p x hnt
      cases hs : storedBranchStep engine G ha j hne p x with
      | stop q y =>
        rw [hs] at hc
        exact ⟨(q,y),by simp [storedBranchLoop,hz,hs],hc⟩
      | advance q y =>
        rw [hs] at hc
        have hr := Fractional.denominator_rank_lt (branchShores G j) (rationalBranchH G j)
          x.val y.val hc.1.1.1 hc.2.2.1
        obtain ⟨out,hout,ho⟩ := ih q y hc.1.1 (Rat.le_of_lt hc.1.2) (by omega)
        exact ⟨out,by simpa [storedBranchLoop,hz,hs] using hout,ho⟩

theorem stored_branch_loop_some_correct (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) (x : BranchPoint G j)
    (hx : Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) p.value x.val)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≤ 0)
    (out : StoredParameter × BranchPoint G j)
    (hout : storedBranchLoop engine G ha j hne fuel p x = some out) :
    Fractional.OptimalRatio (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
      out.1.value out.2.val := by
  induction fuel generalizing p x out with
  | zero => simp [storedBranchLoop] at hout
  | succ fuel ih =>
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · have he : (p,x) = out := by simpa only [storedBranchLoop,hz,ite_true,Option.some.injEq] using hout
      subst out
      exact (Fractional.zero_residual_iff_optimal _ _ _
        (branch_positive_rational_denominators G ha j) p.value x.val hx).mp
          ((cleared_residual_zero_iff G j p x.val).mp hz)
    · have hnt : StoredNonterminal G j p x := by
        refine ⟨hx,?_⟩
        have hz' : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≠ 0 :=
          fun h => hz ((cleared_residual_zero_iff G j p x.val).mpr h)
        grind
      have hc := stored_branch_step_correct engine G ha j hne p x hnt
      cases hs : storedBranchStep engine G ha j hne p x with
      | stop q y =>
        rw [hs] at hc
        have he : (q,y) = out := by simpa only [storedBranchLoop,hz,ite_false,hs,Option.some.injEq] using hout
        subst out
        exact hc
      | advance q y =>
        rw [hs] at hc
        apply ih q y hc.1.1 (Rat.le_of_lt hc.1.2) out
        simpa only [storedBranchLoop,hz,ite_false,hs] using hout

def zeroStoredParameter : StoredParameter := ⟨0,1,by decide⟩

def storedBranchSolveWithFuel (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) (fuel : Nat) :=
  let x₀ := certifiedBranchOracle engine G ha j hne zeroStoredParameter
  let p₀ := standardBranchParameter G ha j x₀.val x₀.property
  storedBranchLoop engine G ha j hne fuel p₀ (certifiedBranchOracle engine G ha j hne p₀)

theorem stored_branch_initial_nonpositive (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (x₀ : BranchPoint G j) :
    let p₀ := standardBranchParameter G ha j x₀.val x₀.property
    Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p₀.value
      (certifiedBranchOracle engine G ha j hne p₀).val ≤ 0 := by
  dsimp only
  have hm := certified_branch_oracle_minimizes engine G ha j hne
    (standardBranchParameter G ha j x₀.val x₀.property)
  have hv : (standardBranchParameter G ha j x₀.val x₀.property).value =
      Fractional.ratio (rationalBranchC G j) (rationalBranchH G j) x₀.val := by
    rw [standard_branch_parameter_value,fractional_branch_ratio_identity]
  rw [hv] at hm ⊢
  exact Fractional.feasible_ratio_initializes _ _ _ (branch_positive_rational_denominators G ha j)
    x₀.val _ ((mem_branch_shores G j x₀.val).mpr x₀.property) hm

theorem stored_branch_finite_termination (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) :
    ∃ out, storedBranchSolveWithFuel engine G ha j hne ((branchShores G j).length+1) = some out ∧
      Fractional.OptimalRatio (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
        out.1.value out.2.val := by
  apply stored_branch_loop_terminates engine G ha j hne
  · exact certified_branch_oracle_minimizes engine G ha j hne _
  · exact stored_branch_initial_nonpositive engine G ha j hne _
  · have h := Fractional.denominator_rank_le (branchShores G j) (rationalBranchH G j)
      (certifiedBranchOracle engine G ha j hne
        (standardBranchParameter G ha j
          (certifiedBranchOracle engine G ha j hne zeroStoredParameter).val
          (certifiedBranchOracle engine G ha j hne zeroStoredParameter).property)).val
    omega

/-- Every actual next stored parameter obeys the proved reset/reflection recurrence. -/
theorem stored_step_parameter_run (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (k : Nat) (p q : StoredParameter)
    (x y : BranchPoint G j) (hr : BranchParameterRun G ha j k p)
    (hx : StoredNonterminal G j p x)
    (hs : storedBranchStep engine G ha j hne p x = .advance q y) :
    BranchParameterRun G ha j (k+1) q := by
  have hc := stored_branch_step_correct engine G ha j hne p x hx
  rw [hs] at hc
  rcases hc.2.2.2 with h | h
  · rw [h]
    exact .reset hr x.val x.property
  · rw [h]
    exact .reflect hr x.val x.property

end Paper2
