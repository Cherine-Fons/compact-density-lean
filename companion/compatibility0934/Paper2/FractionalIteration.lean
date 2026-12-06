import Paper2.FiniteSelections

/-! Exact finite-domain Newton--Dinkelbach semantics and the manuscript's
look-ahead update. All minimizers may be chosen arbitrarily among ties. -/
namespace Paper2
namespace Fractional

def residual (c h : α → Rat) (δ : Rat) (x : α) : Rat := c x - δ * h x
def ratio (c h : α → Rat) (x : α) : Rat := c x / h x
def Minimizes (D : List α) (c h : α → Rat) (δ : Rat) (x : α) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, residual c h δ x ≤ residual c h δ y
def PositiveDenominators (D : List α) (h : α → Rat) : Prop := ∀ x ∈ D, 0 < h x
def OptimalRatio (D : List α) (c h : α → Rat) (δ : Rat) (x : α) : Prop :=
  x ∈ D ∧ δ = ratio c h x ∧ ∀ y ∈ D, δ ≤ ratio c h y
def Nonterminal (D : List α) (c h : α → Rat) (δ : Rat) (x : α) : Prop :=
  Minimizes D c h δ x ∧ residual c h δ x < 0

theorem ratio_mul (c h : α → Rat) (x : α) (hh : 0 < h x) :
    ratio c h x * h x = c x :=
  Rat.div_mul_cancel (Rat.ne_of_gt hh)

theorem residual_zero_at_ratio (c h : α → Rat) (x : α) (hh : 0 < h x) :
    residual c h (ratio c h x) x = 0 := by
  rw [residual, ratio_mul c h x hh]
  grind

theorem ratio_le_iff (c h : α → Rat) (x : α) (δ : Rat) (hh : 0 < h x) :
    ratio c h x ≤ δ ↔ residual c h δ x ≤ 0 := by
  have hc := ratio_mul c h x hh
  constructor
  · intro he
    have hm := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt hh)
    unfold residual
    grind
  · intro he
    apply Rat.le_of_mul_le_mul_right (c := h x) _ hh
    unfold residual at he
    grind

theorem le_ratio_iff (c h : α → Rat) (x : α) (δ : Rat) (hh : 0 < h x) :
    δ ≤ ratio c h x ↔ 0 ≤ residual c h δ x := by
  have hc := ratio_mul c h x hh
  constructor
  · intro he
    have hm := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt hh)
    unfold residual
    grind
  · intro he
    apply Rat.le_of_mul_le_mul_right (c := h x) _ hh
    unfold residual at he
    grind

theorem ratio_lt_iff (c h : α → Rat) (x : α) (δ : Rat) (hh : 0 < h x) :
    ratio c h x < δ ↔ residual c h δ x < 0 := by
  rw [ratio, Rat.div_lt_iff hh]
  unfold residual
  grind

theorem residual_affine_identity (c h : α → Rat) (δ μ : Rat) (x : α) :
    residual c h μ x = residual c h δ x - h x * (μ-δ) := by
  unfold residual
  grind

/-- Every exact minimizing affine function supplies the supergradient inequality. -/
theorem argmin_supergradient (D : List α) (c h : α → Rat) (δ μ : Rat) (x y : α)
    (hx : Minimizes D c h δ x) (hy : Minimizes D c h μ y) :
    residual c h μ y ≤ residual c h δ x - h x*(μ-δ) := by
  rw [← residual_affine_identity]
  exact hy.2 x hx.1

/-- Zero residual characterizes an attained global ratio minimum. -/
theorem zero_residual_iff_optimal (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (δ : Rat) (x : α)
    (hx : Minimizes D c h δ x) :
    residual c h δ x = 0 ↔ OptimalRatio D c h δ x := by
  constructor
  · intro hz
    have hlo := (ratio_le_iff c h x δ (hp x hx.1)).mpr (by grind)
    have hhi := (le_ratio_iff c h x δ (hp x hx.1)).mpr (by grind)
    refine ⟨hx.1,Rat.le_antisymm hhi hlo,?_⟩
    intro y hy
    exact (le_ratio_iff c h y δ (hp y hy)).mpr (by have := hx.2 y hy; grind)
  · intro ho
    rw [ho.2.1]
    exact residual_zero_at_ratio c h x (hp x ho.1)

theorem feasible_ratio_initializes (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (x y : α) (hx : x ∈ D)
    (hy : Minimizes D c h (ratio c h x) y) :
    residual c h (ratio c h x) y ≤ 0 := by
  have hz := residual_zero_at_ratio c h x (hp x hx)
  have hm := hy.2 x hx
  grind

theorem standard_point_decreases (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (δ : Rat) (x : α)
    (hx : Nonterminal D c h δ x) : ratio c h x < δ :=
  (ratio_lt_iff c h x δ (hp x hx.1.1)).mpr hx.2

theorem argmin_denominator_monotone (D : List α) (c h : α → Rat)
    (δ μ : Rat) (x y : α) (hμδ : μ < δ)
    (hx : Minimizes D c h δ x) (hy : Minimizes D c h μ y) : h y ≤ h x := by
  have hxy := hx.2 y hy.1
  have hyx := hy.2 x hx.1
  have he : (δ-μ)*h y ≤ (δ-μ)*h x := by
    unfold residual at hxy hyx
    grind
  exact Rat.le_of_mul_le_mul_left he (by grind)

/-- Equal active slopes force equal intercepts, even with arbitrary tied argmins. -/
theorem equal_active_denominators (D : List α) (c h : α → Rat)
    (δ μ : Rat) (x y : α) (hx : Minimizes D c h δ x)
    (hy : Minimizes D c h μ y) (hh : h y = h x) : c y = c x := by
  have hxy := hx.2 y hy.1
  have hyx := hy.2 x hx.1
  unfold residual at hxy hyx
  rw [hh] at hxy hyx
  grind

/-- A continuing standard/reflected step strictly decreases its selected denominator. -/
theorem next_denominator_strict (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (δ μ : Rat) (x y : α)
    (hx : Nonterminal D c h δ x) (hy : Nonterminal D c h μ y)
    (hnext : μ = ratio c h x ∨ μ = 2*ratio c h x-δ) : h y < h x := by
  have hτ := standard_point_decreases D c h hp δ x hx
  have hm : μ < δ := by rcases hnext with h | h <;> rw [h] <;> grind
  have hle := argmin_denominator_monotone D c h δ μ x y hm hx.1 hy.1
  apply Rat.lt_of_le_of_ne hle
  intro he
  have hc := equal_active_denominators D c h δ μ x y hx.1 hy.1 he
  have hz := residual_zero_at_ratio c h x (hp x hx.1.1)
  have hmul := ratio_mul c h x (hp x hx.1.1)
  have hn := hy.2
  unfold residual at hn hz
  rw [he,hc] at hn
  rcases hnext with h | h
  · rw [h] at hn
    grind
  · rw [h] at hn
    have hprod := Rat.mul_lt_mul_of_pos_right hτ (hp x hx.1.1)
    grind

inductive StepResult (α : Type) where
  | stop (parameter : Rat) (witness : α)
  | advance (parameter : Rat) (witness : α)

def lookAheadStep (c h : α → Rat) (solve : Rat → α) (δ : Rat) (x : α) : StepResult α :=
  let τ := ratio c h x
  let y := solve τ
  if residual c h τ y = 0 then .stop τ y else
    let μ := 2*τ-δ
    let z := solve μ
    if residual c h μ z = 0 then .stop μ z else
      if residual c h μ z < 0 then .advance μ z else .advance τ y

def ExactResidualSolver (D : List α) (c h : α → Rat) (solve : Rat → α) : Prop :=
  ∀ δ, Minimizes D c h δ (solve δ)

theorem look_ahead_step_correct (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (solve : Rat → α)
    (hs : ExactResidualSolver D c h solve) (δ : Rat) (x : α)
    (hx : Nonterminal D c h δ x) :
    match lookAheadStep c h solve δ x with
    | .stop μ y => OptimalRatio D c h μ y
    | .advance μ y => Nonterminal D c h μ y ∧ μ < δ ∧ h y < h x ∧
        (μ = ratio c h x ∨ μ = 2*ratio c h x-δ) := by
  have hτ := standard_point_decreases D c h hp δ x hx
  have hnonpos := feasible_ratio_initializes D c h hp x (solve (ratio c h x)) hx.1.1 (hs _)
  by_cases hz : residual c h (ratio c h x) (solve (ratio c h x)) = 0
  · simp only [lookAheadStep,hz,ite_true]
    exact (zero_residual_iff_optimal D c h hp _ _ (hs _)).mp hz
  · have hy : Nonterminal D c h (ratio c h x) (solve (ratio c h x)) := ⟨hs _,by grind⟩
    by_cases hz' : residual c h (2*ratio c h x-δ) (solve (2*ratio c h x-δ)) = 0
    · simp only [lookAheadStep,hz,hz',ite_false,ite_true]
      exact (zero_residual_iff_optimal D c h hp _ _ (hs _)).mp hz'
    · by_cases hn : residual c h (2*ratio c h x-δ) (solve (2*ratio c h x-δ)) < 0
      · simp only [lookAheadStep,hz,hz',hn,ite_false,ite_true]
        have hz'' : Nonterminal D c h (2*ratio c h x-δ) (solve (2*ratio c h x-δ)) := ⟨hs _,hn⟩
        exact ⟨hz'',by grind,next_denominator_strict D c h hp _ _ _ _ hx hz'' (Or.inr rfl),by simp⟩
      · simp only [lookAheadStep,hz,hz',hn,ite_false]
        exact ⟨hy,hτ,next_denominator_strict D c h hp _ _ _ _ hx hy (Or.inl rfl),by simp⟩

end Fractional
end Paper2
