import Paper2Math.WYZRealIteration

/-! The accelerated selected-minimizer potential argument over the real
numbers. Root existence is proved from finite-domain ratio minimization. -/
noncomputable section
namespace Paper2Math.DKNVReal
open Paper2Math.WYZReal

variable {α : Type*}

def Root (D : List α) (c h : α → ℝ) (ρ : ℝ) : Prop :=
  (∀ x ∈ D, 0 ≤ realResidual c h ρ x) ∧ ∃ x ∈ D, realResidual c h ρ x = 0

def OptimalRatio (D : List α) (c h : α → ℝ) (ρ : ℝ) (x : α) : Prop :=
  x ∈ D ∧ ρ = realRatio c h x ∧ ∀ y ∈ D, ρ ≤ realRatio c h y

def potential (c h : α → ℝ) (ρ : ℝ) (x : α) : ℝ := realResidual c h ρ x

def ExactResidualSolver (D : List α) (c h : α → ℝ) (solve : ℝ → α) : Prop :=
  ∀ δ, RealMinimizes D c h δ (solve δ)

def residualValue (c h : α → ℝ) (solve : ℝ → α) (δ : ℝ) : ℝ :=
  realResidual c h δ (solve δ)

/-- The global supporting-line definition, with no active-affine-slope
restriction. In particular the supplied initial slope need not equal -h(x). -/
def Supergradient (F : ℝ → ℝ) (δ g : ℝ) : Prop :=
  ∀ μ, F μ ≤ F δ + g * (μ-δ)

theorem finite_minimizer_exists (D : List α) (f : α → ℝ) (hne : D ≠ []) :
    ∃ x ∈ D, ∀ y ∈ D, f x ≤ f y := by
  induction D with
  | nil => exact False.elim (hne rfl)
  | cons a xs ih =>
    by_cases ht : xs = []
    · subst xs
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨x,hx,hmin⟩ := ih ht
      by_cases ha : f a ≤ f x
      · refine ⟨a,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact le_trans ha (hmin y hy)
      · refine ⟨x,by simp [hx],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_of_lt (lt_of_not_ge ha)
        · exact hmin y hy

theorem root_exists (D : List α) (c h : α → ℝ) (hne : D ≠ [])
    (hp : RealPositiveDenominators D h) : ∃ ρ, Root D c h ρ := by
  obtain ⟨x,hx,hmin⟩ := finite_minimizer_exists D (realRatio c h) hne
  refine ⟨realRatio c h x,?_,x,hx,?_⟩
  · intro y hy
    have he := (le_div_iff₀ (hp y hy)).mp (hmin y hy)
    unfold realResidual
    linarith
  · unfold realResidual
    rw [real_ratio_mul c h x (hp x hx)]
    ring

theorem residual_value_independent (D : List α) (c h : α → ℝ)
    (s t : ℝ → α) (hs : ExactResidualSolver D c h s)
    (ht : ExactResidualSolver D c h t) (δ : ℝ) :
    residualValue c h s δ = residualValue c h t δ :=
  le_antisymm ((hs δ).2 (t δ) (ht δ).1) ((ht δ).2 (s δ) (hs δ).1)

theorem zero_minimum_optimal (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (δ : ℝ) (x : α)
    (hx : RealMinimizes D c h δ x) (hz : realResidual c h δ x = 0) :
    OptimalRatio D c h δ x := by
  refine ⟨hx.1,?_,?_⟩
  · apply (eq_div_iff (ne_of_gt (hp x hx.1))).mpr
    unfold realResidual at hz
    linarith
  · intro y hy
    apply (le_div_iff₀ (hp y hy)).mpr
    have hm := hx.2 y hy
    unfold realResidual at hm hz
    linarith

theorem root_value_zero (D : List α) (c h : α → ℝ) (ρ : ℝ)
    (hr : Root D c h ρ) (solve : ℝ → α) (hs : ExactResidualSolver D c h solve) :
    residualValue c h solve ρ = 0 := by
  obtain ⟨x,hx,hz⟩ := hr.2
  have hm := (hs ρ).2 x hx
  have hn := hr.1 (solve ρ) (hs ρ).1
  unfold residualValue
  linarith

theorem argmin_supergradient (D : List α) (c h : α → ℝ)
    (solve : ℝ → α) (hs : ExactResidualSolver D c h solve) (δ : ℝ) :
    Supergradient (residualValue c h solve) δ (-h (solve δ)) := by
  intro μ
  have hm := (hs μ).2 (solve δ) (hs δ).1
  unfold residualValue realResidual
  unfold realResidual at hm
  nlinarith only [hm]

theorem selected_potential_monotone {D : List α} {c h : α → ℝ}
    {ρ δ₁ δ₂ : ℝ} {x₁ x₂ : α} (hδ : δ₂ < δ₁) (hroot : ρ ≤ δ₂)
    (h₁ : RealMinimizes D c h δ₁ x₁) (h₂ : RealMinimizes D c h δ₂ x₂) :
    potential c h ρ x₂ ≤ potential c h ρ x₁ := by
  have hs := real_denominator_monotone D c h δ₁ δ₂ x₁ x₂ hδ h₁ h₂
  have hm := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hroot)
  have ha := h₂.2 x₁ h₁.1
  unfold potential realResidual at *
  nlinarith only [hm,ha]

theorem reflected_denominator_halves {D : List α} {c h : α → ℝ}
    {δ δ' : ℝ} {x y : α} (hh : 0 < h x)
    (hx : RealMinimizes D c h δ x) (hy : RealMinimizes D c h δ' y)
    (hnegative : realResidual c h δ x < 0) (hnext : realResidual c h δ' y ≤ 0)
    (hreflect : δ' = 2*realRatio c h x-δ) : 2*h y ≤ h x := by
  have hid := real_ratio_mul c h x hh
  have hlt : realRatio c h x < δ := by
    apply (div_lt_iff₀ hh).mpr
    unfold realResidual at hnegative
    linarith
  have harg := hx.2 y hy.1
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hlt)).mp
  unfold realResidual at harg hnext
  rw [hreflect] at hnext
  nlinarith only [harg,hnext,hid]

theorem reflected_potential_halves {D : List α} {c h : α → ℝ}
    {ρ δ δ' : ℝ} {x y : α} (hh : 0 < h x)
    (hx : RealMinimizes D c h δ x) (hy : RealMinimizes D c h δ' y)
    (hnegative : realResidual c h δ x < 0) (hnext : realResidual c h δ' y ≤ 0)
    (hreflect : δ' = 2*realRatio c h x-δ) (hroot : ρ ≤ δ') :
    2*potential c h ρ y ≤ potential c h ρ x := by
  have hd := reflected_denominator_halves hh hx hy hnegative hnext hreflect
  have hm := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hroot)
  have hlt : realRatio c h x < δ := by
    apply (div_lt_iff₀ hh).mpr
    unfold realResidual at hnegative
    linarith
  have ht : δ' ≤ realRatio c h x := by linarith
  have hm' := mul_le_mul_of_nonneg_right ht (le_of_lt hh)
  have hid := real_ratio_mul c h x hh
  unfold potential realResidual at *
  nlinarith only [hm,hm',hid,hnext]

theorem unsuccessful_potential_halves {D : List α} {c h : α → ℝ}
    {ρ δ₀ δ₁ δ₂ : ℝ} {x₀ x₂ : α} (hh : 0 < h x₀)
    (h₀ : RealMinimizes D c h δ₀ x₀) (h₂ : RealMinimizes D c h δ₂ x₂)
    (horder : δ₂ < δ₀) (hroot : ρ ≤ δ₂)
    (hfirst : δ₁ ≤ realRatio c h x₀)
    (hfailed : 2*δ₂-δ₁ ≤ ρ) (hnext : realResidual c h δ₂ x₂ ≤ 0) :
    2*potential c h ρ x₂ ≤ potential c h ρ x₀ := by
  have hs := real_denominator_monotone D c h δ₀ δ₂ x₀ x₂ horder h₀ h₂
  have hm := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hroot)
  have hm' := mul_le_mul_of_nonneg_right hfailed (le_of_lt hh)
  have hm'' := mul_le_mul_of_nonneg_right hfirst (le_of_lt hh)
  have hid := real_ratio_mul c h x₀ hh
  unfold potential realResidual at *
  nlinarith only [hm,hm',hm'',hid,hnext]

theorem positive_minimum_below_root {D : List α} {c h : α → ℝ}
    {ρ δ : ℝ} {x : α} (hp : RealPositiveDenominators D h) (hr : Root D c h ρ)
    (hx : RealMinimizes D c h δ x) (hv : 0 < realResidual c h δ x) : δ < ρ := by
  obtain ⟨z,hz,hzr⟩ := hr.2
  have hh := hp z hz
  have ha := hx.2 z hz
  apply (mul_lt_mul_iff_right₀ hh).mp
  unfold realResidual at hv ha hzr
  linarith

theorem negative_minimum_above_root {D : List α} {c h : α → ℝ}
    {ρ δ : ℝ} {x : α} (hp : RealPositiveDenominators D h) (hr : Root D c h ρ)
    (hx : RealMinimizes D c h δ x) (hv : realResidual c h δ x < 0) : ρ < δ := by
  have hh := hp x hx.1
  have ha := hr.1 x hx.1
  apply (mul_lt_mul_iff_right₀ hh).mp
  unfold realResidual at hv ha
  linarith

theorem nonnegative_minimum_below_root {D : List α} {c h : α → ℝ}
    {ρ δ : ℝ} {x : α} (hp : RealPositiveDenominators D h) (hr : Root D c h ρ)
    (hx : RealMinimizes D c h δ x) (hv : 0 ≤ realResidual c h δ x) : δ ≤ ρ := by
  obtain ⟨z,hz,hzr⟩ := hr.2
  have hh := hp z hz
  have ha := hx.2 z hz
  apply (mul_le_mul_iff_right₀ hh).mp
  unfold realResidual at hv ha hzr
  linarith

theorem nonpositive_minimum_above_root {D : List α} {c h : α → ℝ}
    {ρ δ : ℝ} {x : α} (hp : RealPositiveDenominators D h) (hr : Root D c h ρ)
    (hx : RealMinimizes D c h δ x) (hv : realResidual c h δ x ≤ 0) : ρ ≤ δ := by
  have hh := hp x hx.1
  have ha := hr.1 x hx.1
  apply (mul_le_mul_iff_right₀ hh).mp
  unfold realResidual at hv ha
  linarith

theorem above_root_nonpositive_minimum {D : List α} {c h : α → ℝ}
    {ρ δ : ℝ} {x : α} (hp : RealPositiveDenominators D h) (hr : Root D c h ρ)
    (hx : RealMinimizes D c h δ x) (hδ : ρ ≤ δ) : realResidual c h δ x ≤ 0 := by
  obtain ⟨z,hz,hzr⟩ := hr.2
  have hm := mul_le_mul_of_nonneg_right hδ (le_of_lt (hp z hz))
  have ha := hx.2 z hz
  unfold realResidual at *
  linarith

def Continues (D : List α) (c h : α → ℝ) (δ : ℝ) (x : α) (δ' : ℝ) : Prop :=
  ∃ y z, RealMinimizes D c h (realRatio c h x) y ∧
    realResidual c h (realRatio c h x) y < 0 ∧
    RealMinimizes D c h (2*realRatio c h x-δ) z ∧
    ((realResidual c h (2*realRatio c h x-δ) z < 0 ∧ δ'=2*realRatio c h x-δ) ∨
      (0 ≤ realResidual c h (2*realRatio c h x-δ) z ∧ δ'=realRatio c h x))

theorem continuation_parameters {D : List α} {c h : α → ℝ}
    {ρ δ δ' : ℝ} {x : α} (hp : RealPositiveDenominators D h) (hr : Root D c h ρ)
    (hx : RealMinimizes D c h δ x) (hv : realResidual c h δ x < 0)
    (hstep : Continues D c h δ x δ') :
    ρ < δ' ∧ δ' < δ ∧ δ' ≤ realRatio c h x ∧
      (δ'=2*realRatio c h x-δ ∨
        (δ'=realRatio c h x ∧ 2*realRatio c h x-δ ≤ ρ)) := by
  obtain ⟨y,z,hy,hyv,hz,hchoice⟩ := hstep
  have hs := real_standard_decreases D c h hp δ x ⟨hx,hv⟩
  rcases hchoice with ⟨hzv,rfl⟩ | ⟨hzv,rfl⟩
  · have hb := negative_minimum_above_root hp hr hz hzv
    exact ⟨hb,by linarith,by linarith,Or.inl rfl⟩
  · have hb := negative_minimum_above_root hp hr hy hyv
    have hf := nonnegative_minimum_below_root hp hr hz hzv
    exact ⟨hb,hs,le_rfl,Or.inr ⟨rfl,hf⟩⟩

theorem two_continuations_halve {D : List α} {c h : α → ℝ}
    {ρ δ₀ δ₁ δ₂ : ℝ} {x₀ x₁ x₂ : α} (hp : RealPositiveDenominators D h)
    (hr : Root D c h ρ) (h₀ : RealMinimizes D c h δ₀ x₀)
    (h₁ : RealMinimizes D c h δ₁ x₁) (h₂ : RealMinimizes D c h δ₂ x₂)
    (hv₀ : realResidual c h δ₀ x₀ < 0) (hv₁ : realResidual c h δ₁ x₁ < 0)
    (hv₂ : realResidual c h δ₂ x₂ < 0)
    (hs₀ : Continues D c h δ₀ x₀ δ₁) (hs₁ : Continues D c h δ₁ x₁ δ₂) :
    2*potential c h ρ x₂ ≤ potential c h ρ x₀ := by
  have p₀ := continuation_parameters hp hr h₀ hv₀ hs₀
  have p₁ := continuation_parameters hp hr h₁ hv₁ hs₁
  rcases p₁.2.2.2 with hrefl | ⟨hstandard,hfailed⟩
  · have hs := reflected_potential_halves (hp x₁ h₁.1) h₁ h₂ hv₁
      (le_of_lt hv₂) hrefl (le_of_lt p₁.1)
    exact le_trans hs (selected_potential_monotone p₀.2.1 (le_of_lt p₀.1) h₀ h₁)
  · exact unsuccessful_potential_halves (hp x₀ h₀.1) h₀ h₂
      (lt_trans p₁.2.1 p₀.2.1) (le_of_lt p₁.1) p₀.2.2.1
      (by simpa only [hstandard] using hfailed) (le_of_lt hv₂)

theorem continued_potential_positive {D : List α} {c h : α → ℝ}
    {ρ δ δ' : ℝ} {x : α} (hp : RealPositiveDenominators D h) (hr : Root D c h ρ)
    (hx : RealMinimizes D c h δ x) (hs : Continues D c h δ x δ') :
    0 < potential c h ρ x := by
  have hn := hr.1 x hx.1
  by_contra hnot
  have hz : potential c h ρ x = 0 := le_antisymm (le_of_not_gt hnot) hn
  have hid := real_ratio_mul c h x (hp x hx.1)
  have he : realRatio c h x = ρ := by
    apply (mul_left_inj' (ne_of_gt (hp x hx.1))).mp
    unfold potential realResidual at hz
    linarith
  obtain ⟨y,_,hy,hyv,_,_⟩ := hs
  have hyroot := hr.1 y hy.1
  rw [he] at hyv
  linarith

end Paper2Math.DKNVReal
