import Paper2Math.DKNVRealPotential

/-! Literal real look-ahead oracle calls, accepted-state traces, and the
first round from an arbitrary negative global supergradient. -/
noncomputable section
namespace Paper2Math.DKNVReal
open Paper2Math.WYZReal

variable {α : Type*}

inductive StepResult (α : Type*) where
  | stop (parameter : ℝ) (witness : α)
  | advance (parameter : ℝ) (witness : α)

/-- Query the standard point first, then the reflected point when needed.
The caller supplies the standard point so that the initial arbitrary slope
is used exactly, before all later slopes come from returned minimizers. -/
def lookAheadAt (c h : α → ℝ) (solve : ℝ → α) (δ τ : ℝ) : StepResult α :=
  let y := solve τ
  if realResidual c h τ y = 0 then .stop τ y else
    let μ := 2*τ-δ
    let z := solve μ
    if realResidual c h μ z = 0 then .stop μ z else
      if realResidual c h μ z < 0 then .advance μ z else .advance τ y

def lookAheadStep (c h : α → ℝ) (solve : ℝ → α) (δ : ℝ) (x : α) : StepResult α :=
  lookAheadAt c h solve δ (realRatio c h x)

theorem feasible_ratio_nonpositive (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (solve : ℝ → α)
    (hs : ExactResidualSolver D c h solve) (x : α) (hx : x ∈ D) :
    realResidual c h (realRatio c h x) (solve (realRatio c h x)) ≤ 0 := by
  have hm := (hs (realRatio c h x)).2 x hx
  have he := real_ratio_mul c h x (hp x hx)
  unfold realResidual at *
  linarith

theorem look_ahead_at_correct (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (solve : ℝ → α)
    (hs : ExactResidualSolver D c h solve) (δ τ : ℝ) (ht : τ < δ)
    (hn : realResidual c h τ (solve τ) ≤ 0) :
    match lookAheadAt c h solve δ τ with
    | .stop μ y => OptimalRatio D c h μ y
    | .advance μ y => RealNonterminal D c h μ y ∧ μ < δ := by
  by_cases hz : realResidual c h τ (solve τ) = 0
  · simp only [lookAheadAt,hz,ite_true]
    exact zero_minimum_optimal D c h hp τ _ (hs _) hz
  · have hy : RealNonterminal D c h τ (solve τ) := ⟨hs _,lt_of_le_of_ne hn hz⟩
    by_cases hz' : realResidual c h (2*τ-δ) (solve (2*τ-δ)) = 0
    · simp only [lookAheadAt,hz,hz',ite_false,ite_true]
      exact zero_minimum_optimal D c h hp _ _ (hs _) hz'
    · by_cases hr : realResidual c h (2*τ-δ) (solve (2*τ-δ)) < 0
      · simp only [lookAheadAt,hz,hz',hr,ite_false,ite_true]
        exact ⟨⟨hs _,hr⟩,by linarith⟩
      · simp only [lookAheadAt,hz,hz',hr,ite_false]
        exact ⟨hy,ht⟩

theorem look_ahead_step_correct (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (solve : ℝ → α)
    (hs : ExactResidualSolver D c h solve) (δ : ℝ) (x : α)
    (hx : RealNonterminal D c h δ x) :
    match lookAheadStep c h solve δ x with
    | .stop μ y => OptimalRatio D c h μ y
    | .advance μ y => RealNonterminal D c h μ y ∧ μ < δ :=
  look_ahead_at_correct D c h hp solve hs δ _
    (real_standard_decreases D c h hp δ x hx)
    (feasible_ratio_nonpositive D c h hp solve hs x hx.1.1)

theorem actual_advance_continues (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (solve : ℝ → α)
    (hs : ExactResidualSolver D c h solve) (δ μ : ℝ) (x y : α)
    (hx : RealNonterminal D c h δ x)
    (hstep : lookAheadStep c h solve δ x = .advance μ y) :
    Continues D c h δ x μ := by
  have hn := feasible_ratio_nonpositive D c h hp solve hs x hx.1.1
  by_cases hz : realResidual c h (realRatio c h x) (solve (realRatio c h x)) = 0
  · simp [lookAheadStep,lookAheadAt,hz] at hstep
  · by_cases hz' : realResidual c h (2*realRatio c h x-δ)
        (solve (2*realRatio c h x-δ)) = 0
    · simp [lookAheadStep,lookAheadAt,hz,hz'] at hstep
    · refine ⟨solve (realRatio c h x),solve (2*realRatio c h x-δ),
        hs _,lt_of_le_of_ne hn hz,hs _,?_⟩
      by_cases hr : realResidual c h (2*realRatio c h x-δ)
          (solve (2*realRatio c h x-δ)) < 0
      · simp only [lookAheadStep,lookAheadAt,hz,hz',hr,ite_false,ite_true] at hstep
        cases hstep
        exact Or.inl ⟨hr,rfl⟩
      · simp only [lookAheadStep,lookAheadAt,hz,hz',hr,ite_false] at hstep
        cases hstep
        exact Or.inr ⟨le_of_not_gt hr,rfl⟩

def acceleratedLoop (c h : α → ℝ) (solve : ℝ → α) : Nat → ℝ → α → Option (ℝ × α)
  | 0,_,_ => none
  | fuel+1,δ,x =>
    if realResidual c h δ x = 0 then some (δ,x) else
      match lookAheadStep c h solve δ x with
      | .stop μ y => some (μ,y)
      | .advance μ y => acceleratedLoop c h solve fuel μ y

theorem accelerated_loop_some_correct (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (solve : ℝ → α)
    (hs : ExactResidualSolver D c h solve) (fuel : Nat) (δ : ℝ) (x : α)
    (hx : RealMinimizes D c h δ x) (hn : realResidual c h δ x ≤ 0)
    (out : ℝ × α) (hout : acceleratedLoop c h solve fuel δ x = some out) :
    OptimalRatio D c h out.1 out.2 := by
  induction fuel generalizing δ x with
  | zero => simp [acceleratedLoop] at hout
  | succ fuel ih =>
    by_cases hz : realResidual c h δ x = 0
    · have he : (δ,x)=out := by
        simpa only [acceleratedLoop,hz,ite_true,Option.some.injEq] using hout
      rw [← he]
      exact zero_minimum_optimal D c h hp δ x hx hz
    · have hnt : RealNonterminal D c h δ x := ⟨hx,lt_of_le_of_ne hn hz⟩
      have hc := look_ahead_step_correct D c h hp solve hs δ x hnt
      cases hstep : lookAheadStep c h solve δ x with
      | stop μ y =>
        rw [hstep] at hc
        have he : (μ,y)=out := by
          simpa only [acceleratedLoop,hz,ite_false,hstep,Option.some.injEq] using hout
        rw [← he]
        exact hc
      | advance μ y =>
        rw [hstep] at hc
        apply ih μ y hc.1.1 (le_of_lt hc.1.2)
        simpa only [acceleratedLoop,hz,ite_false,hstep] using hout

abbrev State (α : Type*) := ℝ × α

/-- This semantic run permits every exact minimizer at every call, including
different tie choices on repeated parameters. It records sources of actual
continuations only, so every recorded potential is strictly positive. -/
inductive AdvanceRun (D : List α) (c h : α → ℝ) :
    ℝ → α → List (State α) → Prop
  | nil (δ) (x) : AdvanceRun D c h δ x []
  | cons {δ μ x y states} (nonterminal : RealNonterminal D c h δ x)
      (step : Continues D c h δ x μ) (tail : AdvanceRun D c h μ y states) :
      AdvanceRun D c h δ x ((δ,x)::states)

theorem run_potentials_positive (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (ρ : ℝ) (hr : Root D c h ρ)
    (δ : ℝ) (x : α) (states : List (State α))
    (hrun : AdvanceRun D c h δ x states) :
    ∀ a ∈ states.map (fun s => potential c h ρ s.2), 0 < a := by
  induction hrun with
  | nil => simp
  | @cons δ μ x y states hx hs ht ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact continued_potential_positive hp hr hx.1 hs
    · exact ih a ha

theorem run_potential_chain (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (ρ : ℝ) (hr : Root D c h ρ)
    (δ : ℝ) (x : α) (states : List (State α))
    (hrun : AdvanceRun D c h δ x states) :
    RealTwoStepChain (states.map (fun s => potential c h ρ s.2)) := by
  induction hrun with
  | nil => trivial
  | @cons δ μ x y states hx hs ht ih =>
    cases ht with
    | nil => trivial
    | @cons _ ν _ z rest hy hs' ht' =>
      cases ht' with
      | nil => trivial
      | cons hz hs'' ht'' =>
        exact ⟨two_continuations_halve hp hr hx.1 hy.1 hz.1 hx.2 hy.2 hz.2 hs hs',ih⟩

theorem accelerated_loop_none_produces_run (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (solve : ℝ → α)
    (hs : ExactResidualSolver D c h solve) (fuel : Nat) (δ : ℝ) (x : α)
    (hx : RealMinimizes D c h δ x) (hn : realResidual c h δ x ≤ 0)
    (hout : acceleratedLoop c h solve fuel δ x = none) :
    ∃ states, AdvanceRun D c h δ x states ∧ states.length = fuel := by
  induction fuel generalizing δ x with
  | zero => exact ⟨[],.nil δ x,rfl⟩
  | succ fuel ih =>
    by_cases hz : realResidual c h δ x = 0
    · simp [acceleratedLoop,hz] at hout
    · have hnt : RealNonterminal D c h δ x := ⟨hx,lt_of_le_of_ne hn hz⟩
      have hc := look_ahead_step_correct D c h hp solve hs δ x hnt
      cases hstep : lookAheadStep c h solve δ x with
      | stop μ y => simp [acceleratedLoop,hz,hstep] at hout
      | advance μ y =>
        rw [hstep] at hc
        have he : acceleratedLoop c h solve fuel μ y = none := by
          simpa only [acceleratedLoop,hz,ite_false,hstep] using hout
        obtain ⟨states,hr,hl⟩ := ih μ y hc.1.1 (le_of_lt hc.1.2) he
        refine ⟨(δ,x)::states,.cons hnt ?_ hr,by simp [hl]⟩
        exact actual_advance_continues D c h hp solve hs δ μ x y hnt hstep

/-- A genuine arbitrary initial supergradient places its Newton intercept
above the root. No equality g=-h(x) is used. -/
theorem supergradient_newton_bounds (D : List α) (c h : α → ℝ)
    (solve : ℝ → α) (hs : ExactResidualSolver D c h solve)
    (ρ δ r g : ℝ) (hr : Root D c h ρ)
    (hv : r = residualValue c h solve δ) (hn : r < 0) (hg : g < 0)
    (hsg : Supergradient (residualValue c h solve) δ g) :
    ρ ≤ δ-r/g ∧ δ-r/g < δ := by
  have hzero := root_value_zero D c h ρ hr solve hs
  have hslope := hsg ρ
  rw [hzero,← hv] at hslope
  have hmul : r/g*g=r := div_mul_cancel₀ _ (ne_of_lt hg)
  have hratio : 0 < r/g := div_pos_of_neg_of_neg hn hg
  refine ⟨?_,by linarith⟩
  by_contra hnot
  have hbad := mul_lt_mul_of_neg_right (lt_of_not_ge hnot) hg
  nlinarith only [hslope,hmul,hbad]

/-- The supplied value and slope are used literally in the first round.
Every continued state then stores the returned minimizer's affine slope. -/
def acceleratedFromSupergradient (c h : α → ℝ) (solve : ℝ → α)
    (fuel : Nat) (δ r g : ℝ) : Option (ℝ × α) :=
  if r = 0 then some (δ,solve δ) else
    match lookAheadAt c h solve δ (δ-r/g) with
    | .stop μ y => some (μ,y)
    | .advance μ y => acceleratedLoop c h solve fuel μ y

end Paper2Math.DKNVReal
