import Paper2.DKNVPotential
import Paper2.FractionalIteration

/-! Direct connection of the executable fractional step to the proved potential
inequalities. Exact residual minimizers retain the implementation's arbitrary
tie choices. -/
namespace Paper2
namespace DKNV

/-- The ordinary attained ratio optimum is precisely a residual root. -/
theorem optimal_ratio_is_root {α : Type} (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h) (ρ : Rat) (z : α)
    (hz : Fractional.OptimalRatio D c h ρ z) : Root D c h ρ := by
  refine ⟨?_, z, hz.1, ?_⟩
  · intro x hx
    exact (Fractional.le_ratio_iff c h x ρ (hp x hx)).mp (hz.2.2 x hx)
  · rw [hz.2.1]
    exact Fractional.residual_zero_at_ratio c h z (hp z hz.1)

/-- An actual `advance` result supplies all exact sign-test witnesses. -/
theorem actual_advance_continues {α : Type} (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h) (solve : Rat → α)
    (hs : Fractional.ExactResidualSolver D c h solve) (δ μ : Rat) (x y : α)
    (hx : Fractional.Nonterminal D c h δ x)
    (hstep : Fractional.lookAheadStep c h solve δ x = .advance μ y) :
    Continues D c h δ x μ := by
  have hn := Fractional.feasible_ratio_initializes D c h hp x
    (solve (Fractional.ratio c h x)) hx.1.1 (hs _)
  by_cases hz : Fractional.residual c h (Fractional.ratio c h x)
      (solve (Fractional.ratio c h x)) = 0
  · simp [Fractional.lookAheadStep, hz] at hstep
  · by_cases hz' : Fractional.residual c h (2 * Fractional.ratio c h x - δ)
        (solve (2 * Fractional.ratio c h x - δ)) = 0
    · simp [Fractional.lookAheadStep, hz, hz'] at hstep
    · refine ⟨solve (standardPoint c h x), solve (2 * standardPoint c h x - δ),
        hs _, ?_, hs _, ?_⟩
      · change Fractional.residual c h (Fractional.ratio c h x)
          (solve (Fractional.ratio c h x)) < 0
        grind
      · by_cases hr : Fractional.residual c h (2 * Fractional.ratio c h x - δ)
            (solve (2 * Fractional.ratio c h x - δ)) < 0
        · simp only [Fractional.lookAheadStep, hz, hz', hr, ite_false, ite_true] at hstep
          cases hstep
          exact Or.inl ⟨hr, rfl⟩
        · simp only [Fractional.lookAheadStep, hz, hz', hr, ite_false] at hstep
          cases hstep
          refine Or.inr ⟨?_, rfl⟩
          change 0 < Fractional.residual c h (2 * Fractional.ratio c h x - δ)
            (solve (2 * Fractional.ratio c h x - δ))
          grind

/-- Every executed continuation has a positive selected potential at its source. -/
theorem actual_advance_potential_positive {α : Type} (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h) (solve : Rat → α)
    (hs : Fractional.ExactResidualSolver D c h solve) (ρ δ μ : Rat) (x y : α)
    (hr : Root D c h ρ) (hx : Fractional.Nonterminal D c h δ x)
    (hstep : Fractional.lookAheadStep c h solve δ x = .advance μ y) :
    0 < potential c h ρ x :=
  continued_potential_positive hp hr hx.1
    (actual_advance_continues D c h hp solve hs δ μ x y hx hstep)

/-- The actual implementation halves the selected potential across two advances. -/
theorem actual_two_advances_halve {α : Type} (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h) (solve : Rat → α)
    (hs : Fractional.ExactResidualSolver D c h solve) (ρ δ₀ δ₁ δ₂ : Rat) (x₀ x₁ x₂ : α)
    (hr : Root D c h ρ) (hx₀ : Fractional.Nonterminal D c h δ₀ x₀)
    (hstep₀ : Fractional.lookAheadStep c h solve δ₀ x₀ = .advance δ₁ x₁)
    (hstep₁ : Fractional.lookAheadStep c h solve δ₁ x₁ = .advance δ₂ x₂) :
    0 ≤ potential c h ρ x₂ ∧ 2 * potential c h ρ x₂ ≤ potential c h ρ x₀ := by
  have hc₀ := Fractional.look_ahead_step_correct D c h hp solve hs δ₀ x₀ hx₀
  rw [hstep₀] at hc₀
  have hc₁ := Fractional.look_ahead_step_correct D c h hp solve hs δ₁ x₁ hc₀.1
  rw [hstep₁] at hc₁
  exact two_continuations_halve hp hr hx₀.1 hc₀.1.1 hc₁.1.1 hx₀.2 hc₀.1.2 hc₁.1.2
    (actual_advance_continues D c h hp solve hs δ₀ δ₁ x₀ x₁ hx₀ hstep₀)
    (actual_advance_continues D c h hp solve hs δ₁ δ₂ x₁ x₂ hc₀.1 hstep₁)

end DKNV
end Paper2
