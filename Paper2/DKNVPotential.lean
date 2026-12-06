import Paper2.FiniteSelections

/-!
Rational finite-domain specialization of the accelerated Newton--Dinkelbach
potential argument. The selected oracle minimizer itself defines the potential;
no tie-breaking convention is imposed. These analytic lemmas do not by
themselves prove the dimension-only bound on geometric ternary-sum sequences.
-/

namespace Paper2
namespace DKNV

def residual {α : Type} (c h : α → Rat) (δ : Rat) (x : α) : Rat :=
  c x - δ * h x

def Minimizes {α : Type} (D : List α) (c h : α → Rat) (δ : Rat) (x : α) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, residual c h δ x ≤ residual c h δ y

def PositiveDenominators {α : Type} (D : List α) (h : α → Rat) : Prop :=
  ∀ x ∈ D, 0 < h x

def Root {α : Type} (D : List α) (c h : α → Rat) (ρ : Rat) : Prop :=
  (∀ x ∈ D, 0 ≤ residual c h ρ x) ∧ ∃ x ∈ D, residual c h ρ x = 0

def standardPoint {α : Type} (c h : α → Rat) (x : α) : Rat := c x / h x

def potential {α : Type} (c h : α → Rat) (ρ : Rat) (x : α) : Rat :=
  residual c h ρ x

theorem standard_point_identity {α : Type} (c h : α → Rat) (x : α)
    (hh : 0 < h x) : standardPoint c h x * h x = c x :=
  Rat.div_mul_cancel (Rat.ne_of_gt hh)

theorem standard_point_lt_parameter {α : Type} (c h : α → Rat) (δ : Rat) (x : α)
    (hh : 0 < h x) (hr : residual c h δ x < 0) : standardPoint c h x < δ := by
  apply (Rat.div_lt_iff hh).mpr
  unfold residual at hr
  grind

/-- Any two exact minimizers have monotone denominators as the parameter decreases. -/
theorem minimizing_denominator_monotone {α : Type} {D : List α} {c h : α → Rat}
    {δ₁ δ₂ : Rat} {x₁ x₂ : α} (hδ : δ₂ < δ₁)
    (h₁ : Minimizes D c h δ₁ x₁) (h₂ : Minimizes D c h δ₂ x₂) : h x₂ ≤ h x₁ := by
  have ha := h₁.2 x₂ h₂.1
  have hb := h₂.2 x₁ h₁.1
  apply Rat.le_of_mul_le_mul_left (c := δ₁ - δ₂)
  · unfold residual at ha hb
    grind
  · grind

/-- The selected-minimizer potential is nonincreasing between strict parameter decreases. -/
theorem selected_potential_monotone {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ₁ δ₂ : Rat} {x₁ x₂ : α} (hδ : δ₂ < δ₁) (hroot : ρ ≤ δ₂)
    (h₁ : Minimizes D c h δ₁ x₁) (h₂ : Minimizes D c h δ₂ x₂) :
    potential c h ρ x₂ ≤ potential c h ρ x₁ := by
  have hs := minimizing_denominator_monotone hδ h₁ h₂
  have hm := Rat.mul_le_mul_of_nonneg_left hs (show 0 ≤ δ₂ - ρ by grind)
  have ha := h₂.2 x₁ h₁.1
  unfold potential residual at *
  grind

theorem selected_potential_nonneg {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ : Rat} {x : α} (hr : Root D c h ρ) (hx : Minimizes D c h δ x) :
    0 ≤ potential c h ρ x := hr.1 x hx.1

/-- A successful reflected step halves the next selected denominator. -/
theorem reflected_denominator_halves {α : Type} {D : List α} {c h : α → Rat}
    {δ δ' : Rat} {x y : α} (hh : 0 < h x)
    (hx : Minimizes D c h δ x) (hy : Minimizes D c h δ' y)
    (hnegative : residual c h δ x < 0) (hnext : residual c h δ' y ≤ 0)
    (hreflect : δ' = 2 * standardPoint c h x - δ) : 2 * h y ≤ h x := by
  have hid := standard_point_identity c h x hh
  have hlt := standard_point_lt_parameter c h δ x hh hnegative
  have harg := hx.2 y hy.1
  apply Rat.le_of_mul_le_mul_left (c := δ - standardPoint c h x)
  · unfold residual at harg hnext hnegative
    rw [hreflect] at hnext
    rw [← hid] at harg
    grind
  · grind

/-- A successful reflection halves the actual selected-minimizer potential in one step. -/
theorem reflected_potential_halves {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ δ' : Rat} {x y : α} (hh : 0 < h x)
    (hx : Minimizes D c h δ x) (hy : Minimizes D c h δ' y)
    (hnegative : residual c h δ x < 0) (hnext : residual c h δ' y ≤ 0)
    (hreflect : δ' = 2 * standardPoint c h x - δ) (hroot : ρ ≤ δ') :
    2 * potential c h ρ y ≤ potential c h ρ x := by
  have hd := reflected_denominator_halves hh hx hy hnegative hnext hreflect
  have hm := Rat.mul_le_mul_of_nonneg_left hd (show 0 ≤ δ' - ρ by grind)
  have hlt := standard_point_lt_parameter c h δ x hh hnegative
  have ht : δ' ≤ standardPoint c h x := by grind
  have hm' := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt hh)
  have hid := standard_point_identity c h x hh
  unfold potential residual at *
  grind

/--
If the second step is standard because reflection crossed the root, its potential
halves relative to the preceding state. The first step may be either kind.
-/
theorem unsuccessful_potential_halves {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ₀ δ₁ δ₂ : Rat} {x₀ x₂ : α} (hh : 0 < h x₀)
    (h₀ : Minimizes D c h δ₀ x₀) (h₂ : Minimizes D c h δ₂ x₂)
    (horder : δ₂ < δ₀) (hroot : ρ ≤ δ₂)
    (hfirst : δ₁ ≤ standardPoint c h x₀)
    (hfailed : 2 * δ₂ - δ₁ ≤ ρ) (hnext : residual c h δ₂ x₂ ≤ 0) :
    2 * potential c h ρ x₂ ≤ potential c h ρ x₀ := by
  have hs := minimizing_denominator_monotone horder h₀ h₂
  have hm := Rat.mul_le_mul_of_nonneg_left hs (show 0 ≤ δ₂ - ρ by grind)
  have hm' := Rat.mul_le_mul_of_nonneg_right hfailed (Rat.le_of_lt hh)
  have hm'' := Rat.mul_le_mul_of_nonneg_right hfirst (Rat.le_of_lt hh)
  have hid := standard_point_identity c h x₀ hh
  unfold potential residual at *
  grind

/-- A positive exact residual minimum certifies that the parameter lies below the root. -/
theorem positive_minimum_below_root {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ : Rat} {x : α} (hpos : PositiveDenominators D h) (hr : Root D c h ρ)
    (hx : Minimizes D c h δ x) (hval : 0 < residual c h δ x) : δ < ρ := by
  obtain ⟨z, hz, hzroot⟩ := hr.2
  have hh := hpos z hz
  have ha := hx.2 z hz
  apply Rat.lt_of_mul_lt_mul_right (c := h z)
  · unfold residual at *
    grind
  · exact Rat.le_of_lt hh

/-- A negative minimum certifies that the parameter lies strictly above the root. -/
theorem negative_minimum_above_root {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ : Rat} {x : α} (hpos : PositiveDenominators D h) (hr : Root D c h ρ)
    (hx : Minimizes D c h δ x) (hval : residual c h δ x < 0) : ρ < δ := by
  have hh := hpos x hx.1
  have ha := hr.1 x hx.1
  apply Rat.lt_of_mul_lt_mul_right (c := h x)
  · unfold residual at *
    grind
  · exact Rat.le_of_lt hh

/-- The actual two-step halving inequality, for arbitrary selected exact minimizers. -/
theorem two_step_potential_halving {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ₀ δ₁ δ₂ : Rat} {x₀ x₁ x₂ : α} (hpos : PositiveDenominators D h)
    (h₀ : Minimizes D c h δ₀ x₀) (h₁ : Minimizes D c h δ₁ x₁)
    (h₂ : Minimizes D c h δ₂ x₂) (hδ₀ : δ₁ < δ₀) (hδ₁ : δ₂ < δ₁)
    (hroot : ρ ≤ δ₂) (hfirst : δ₁ ≤ standardPoint c h x₀)
    (hnegative : residual c h δ₁ x₁ < 0) (hnext : residual c h δ₂ x₂ ≤ 0)
    (hupdate : δ₂ = 2 * standardPoint c h x₁ - δ₁ ∨
      (δ₂ = standardPoint c h x₁ ∧ 2 * standardPoint c h x₁ - δ₁ ≤ ρ)) :
    2 * potential c h ρ x₂ ≤ potential c h ρ x₀ := by
  rcases hupdate with hsuccess | ⟨hstd, hfailed⟩
  · have hs := reflected_potential_halves (hpos x₁ h₁.1) h₁ h₂ hnegative hnext hsuccess hroot
    have hm := selected_potential_monotone hδ₀ (show ρ ≤ δ₁ by grind) h₀ h₁
    exact Rat.le_trans hs hm
  · apply unsuccessful_potential_halves (hpos x₀ h₀.1) h₀ h₂
      (by grind) hroot hfirst
    · simpa only [hstd] using hfailed
    · exact hnext

/--
An actual nonterminal look-ahead transition: both trial points are minimized,
and only the sign of the reflected residual chooses the next parameter.
-/
def Continues {α : Type} (D : List α) (c h : α → Rat) (δ : Rat) (x : α)
    (δ' : Rat) : Prop :=
  ∃ y z, Minimizes D c h (standardPoint c h x) y ∧
    residual c h (standardPoint c h x) y < 0 ∧
    Minimizes D c h (2 * standardPoint c h x - δ) z ∧
    ((residual c h (2 * standardPoint c h x - δ) z < 0 ∧
        δ' = 2 * standardPoint c h x - δ) ∨
      (0 < residual c h (2 * standardPoint c h x - δ) z ∧
        δ' = standardPoint c h x))

/-- The parameter conditions used in halving follow from actual exact sign tests. -/
theorem continuation_parameters {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ δ' : Rat} {x : α} (hpos : PositiveDenominators D h) (hr : Root D c h ρ)
    (hx : Minimizes D c h δ x) (hval : residual c h δ x < 0)
    (hstep : Continues D c h δ x δ') :
    ρ < δ' ∧ δ' < δ ∧ δ' ≤ standardPoint c h x ∧
      (δ' = 2 * standardPoint c h x - δ ∨
       (δ' = standardPoint c h x ∧ 2 * standardPoint c h x - δ ≤ ρ)) := by
  obtain ⟨y, z, hy, hyval, hz, hchoice⟩ := hstep
  have hs := standard_point_lt_parameter c h δ x (hpos x hx.1) hval
  rcases hchoice with ⟨hzval, heq⟩ | ⟨hzval, heq⟩
  · have hb := negative_minimum_above_root hpos hr hz hzval
    refine ⟨by grind, by grind, by grind, Or.inl heq⟩
  · have hb := negative_minimum_above_root hpos hr hy hyval
    have hf := positive_minimum_below_root hpos hr hz hzval
    exact ⟨by grind, by grind, by grind, Or.inr ⟨heq, Rat.le_of_lt hf⟩⟩

/-- Halving from two actual executable sign-based transitions, with no potential premise. -/
theorem two_continuations_halve {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ₀ δ₁ δ₂ : Rat} {x₀ x₁ x₂ : α} (hpos : PositiveDenominators D h)
    (hr : Root D c h ρ) (h₀ : Minimizes D c h δ₀ x₀)
    (h₁ : Minimizes D c h δ₁ x₁) (h₂ : Minimizes D c h δ₂ x₂)
    (hval₀ : residual c h δ₀ x₀ < 0) (hval₁ : residual c h δ₁ x₁ < 0)
    (hval₂ : residual c h δ₂ x₂ < 0)
    (hstep₀ : Continues D c h δ₀ x₀ δ₁) (hstep₁ : Continues D c h δ₁ x₁ δ₂) :
    0 ≤ potential c h ρ x₂ ∧ 2 * potential c h ρ x₂ ≤ potential c h ρ x₀ := by
  have hp₀ := continuation_parameters hpos hr h₀ hval₀ hstep₀
  have hp₁ := continuation_parameters hpos hr h₁ hval₁ hstep₁
  exact ⟨selected_potential_nonneg hr h₂,
    two_step_potential_halving hpos h₀ h₁ h₂ hp₀.2.1 hp₁.2.1
      (Rat.le_of_lt hp₁.1) hp₀.2.2.1 hval₁ (Rat.le_of_lt hval₂) hp₁.2.2.2⟩

/-- Zero selected potential makes its standard Newton point exactly the root. -/
theorem zero_potential_standard_root {α : Type} (c h : α → Rat) (ρ : Rat) (x : α)
    (hh : 0 < h x) (hz : potential c h ρ x = 0) : standardPoint c h x = ρ := by
  have hid := standard_point_identity c h x hh
  unfold potential residual at hz
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right (c := h x) _ hh
    grind
  · apply Rat.le_of_mul_le_mul_right (c := h x) _ hh
    grind

/-- Every state that actually continues has a strictly positive selected potential. -/
theorem continued_potential_positive {α : Type} {D : List α} {c h : α → Rat}
    {ρ δ δ' : Rat} {x : α} (hpos : PositiveDenominators D h) (hr : Root D c h ρ)
    (hx : Minimizes D c h δ x) (hstep : Continues D c h δ x δ') :
    0 < potential c h ρ x := by
  have hn := selected_potential_nonneg hr hx
  apply Classical.byContradiction
  intro hnot
  have hz : potential c h ρ x = 0 := by grind
  have hs := zero_potential_standard_root c h ρ x (hpos x hx.1) hz
  obtain ⟨y, _, hy, hyval, _, _⟩ := hstep
  have hnonneg := hr.1 y hy.1
  rw [hs] at hyval
  grind

end DKNV
end Paper2
