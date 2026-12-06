import Paper2.StoredBranchLoop
import Paper2.DKNVRunBridge

/-! The unreduced integer-pair implementation satisfies the accelerated
potential hypotheses, including both actually executed residual sign tests. -/
namespace Paper2

theorem stored_advance_continues (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p q : StoredParameter) (x w : BranchPoint G j)
    (_hx : StoredNonterminal G j p x)
    (hstep : storedBranchStep engine G ha j hne p x = .advance q w) :
    DKNV.Continues (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
      p.value x.val q.value := by
  let standard := standardBranchParameter G ha j x.val x.property
  let y := certifiedBranchOracle engine G ha j hne standard
  let reflected := reflectedParameter p standard
  let z := certifiedBranchOracle engine G ha j hne reflected
  have hstd : standard.value = DKNV.standardPoint (rationalBranchC G j) (rationalBranchH G j) x.val := by
    rw [show DKNV.standardPoint (rationalBranchC G j) (rationalBranchH G j) x.val =
      Fractional.ratio (rationalBranchC G j) (rationalBranchH G j) x.val from rfl,
      fractional_branch_ratio_identity]
    exact standard_branch_parameter_value G ha j x.val x.property
  have href : reflected.value = 2*DKNV.standardPoint (rationalBranchC G j)
      (rationalBranchH G j) x.val-p.value := by rw [reflected_parameter_value,hstd]
  have hy := certified_branch_oracle_minimizes engine G ha j hne standard
  have hz := certified_branch_oracle_minimizes engine G ha j hne reflected
  have hnonpos := stored_branch_initial_nonpositive engine G ha j hne x
  change Fractional.residual (rationalBranchC G j) (rationalBranchH G j) standard.value y.val ≤ 0 at hnonpos
  change (if clearedResidual G j standard.numerator standard.denominator y.val = 0 then
    StoredStepResult.stop standard y else
    if clearedResidual G j reflected.numerator reflected.denominator z.val = 0 then
      StoredStepResult.stop reflected z else
    if clearedResidual G j reflected.numerator reflected.denominator z.val < 0 then
      StoredStepResult.advance reflected z else StoredStepResult.advance standard y) = .advance q w at hstep
  by_cases hzy : clearedResidual G j standard.numerator standard.denominator y.val = 0
  · simp only [hzy,ite_true] at hstep
    cases hstep
  · rw [ite_eq_right hzy] at hstep
    have hynz : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) standard.value y.val ≠ 0 :=
      fun h => hzy ((cleared_residual_zero_iff G j standard y.val).mpr h)
    have hyneg : DKNV.residual (rationalBranchC G j) (rationalBranchH G j) standard.value y.val < 0 := by
      change Fractional.residual _ _ _ _ < 0
      grind
    by_cases hzz : clearedResidual G j reflected.numerator reflected.denominator z.val = 0
    · simp only [hzz,ite_true] at hstep
      cases hstep
    · rw [ite_eq_right hzz] at hstep
      have hznz : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) reflected.value z.val ≠ 0 :=
        fun h => hzz ((cleared_residual_zero_iff G j reflected z.val).mpr h)
      refine ⟨y.val,z.val,?_,?_,?_,?_⟩
      · rw [← hstd]
        exact hy
      · rw [← hstd]
        exact hyneg
      · rw [← href]
        exact hz
      · by_cases hneg : clearedResidual G j reflected.numerator reflected.denominator z.val < 0
        · rw [ite_eq_left hneg] at hstep
          simp only [StoredStepResult.advance.injEq] at hstep
          rw [← hstep.1]
          refine Or.inl ⟨?_,href⟩
          rw [← href]
          exact (cleared_residual_negative_iff G j reflected z.val).mp hneg
        · rw [ite_eq_right hneg] at hstep
          simp only [StoredStepResult.advance.injEq] at hstep
          rw [← hstep.1]
          refine Or.inr ⟨?_,hstd⟩
          rw [← href]
          have hn : ¬ Fractional.residual (rationalBranchC G j) (rationalBranchH G j) reflected.value z.val < 0 :=
            fun h => hneg ((cleared_residual_negative_iff G j reflected z.val).mpr h)
          change 0 < Fractional.residual _ _ _ _
          grind

theorem stored_advance_positive_potential (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p q : StoredParameter) (x y : BranchPoint G j)
    (ρ : Rat) (hroot : DKNV.Root (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) ρ)
    (hx : StoredNonterminal G j p x)
    (hstep : storedBranchStep engine G ha j hne p x = .advance q y) :
    0 < DKNV.potential (rationalBranchC G j) (rationalBranchH G j) ρ x.val :=
  DKNV.continued_potential_positive (branch_positive_rational_denominators G ha j) hroot hx.1
    (stored_advance_continues engine G ha j hne p q x y hx hstep)

theorem stored_two_advances_halve (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p₀ p₁ p₂ : StoredParameter) (x₀ x₁ x₂ : BranchPoint G j)
    (ρ : Rat) (hroot : DKNV.Root (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) ρ)
    (hx : StoredNonterminal G j p₀ x₀)
    (hs₀ : storedBranchStep engine G ha j hne p₀ x₀ = .advance p₁ x₁)
    (hs₁ : storedBranchStep engine G ha j hne p₁ x₁ = .advance p₂ x₂) :
    2*DKNV.potential (rationalBranchC G j) (rationalBranchH G j) ρ x₂.val ≤
      DKNV.potential (rationalBranchC G j) (rationalBranchH G j) ρ x₀.val := by
  have hc₀ := stored_branch_step_correct engine G ha j hne p₀ x₀ hx
  rw [hs₀] at hc₀
  have hc₁ := stored_branch_step_correct engine G ha j hne p₁ x₁ hc₀.1
  rw [hs₁] at hc₁
  exact (DKNV.two_continuations_halve (branch_positive_rational_denominators G ha j) hroot
    hx.1 hc₀.1.1 hc₁.1.1 hx.2 hc₀.1.2 hc₁.1.2
    (stored_advance_continues engine G ha j hne p₀ p₁ x₀ x₁ hx hs₀)
    (stored_advance_continues engine G ha j hne p₁ p₂ x₁ x₂ hc₀.1 hs₁)).2

end Paper2
