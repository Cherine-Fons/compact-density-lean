import Paper2Math.BlossomNewtonModel

/-! Exact full-family versus positive-family residual identities, including
the zero-denominator members that make reflected zero unsafe as an exit. -/
noncomputable section
namespace Paper2Math.BlossomNewton
open Paper2

variable {α : Type*}

def PositiveMinimizes (S : Family α) (p : StoredParameter) (x : α) : Prop :=
  x ∈ positiveDomain S ∧ ∀ y ∈ positiveDomain S, rawResidual S p x ≤ rawResidual S p y

theorem zero_member_residual (S : Family α) (p : StoredParameter) (x : α)
    (hx : x ∈ S.domain) (hz : S.B x=0) : rawResidual S p x=0 := by
  have ha := S.trivial_zero x hx hz
  simp only [rawResidual,hz,ha,mul_zero,sub_zero]

theorem negative_full_minimum_iff (S : Family α) (p : StoredParameter) (x : α)
    (hx : FullMinimizes S p x) :
    rawResidual S p x<0 ↔ ∃ y ∈ positiveDomain S, rawResidual S p y<0 := by
  constructor
  · intro hn
    exact ⟨x,(mem_positive_domain S x).mpr
      ⟨hx.1,negative_denominator_positive S p x hx.1 hn⟩,hn⟩
  · rintro ⟨y,hy,hn⟩
    exact lt_of_le_of_lt (hx.2 y ((mem_positive_domain S y).mp hy).1) hn

theorem negative_full_is_positive_minimum (S : Family α) (p : StoredParameter) (x : α)
    (hx : FullMinimizes S p x) (hn : rawResidual S p x<0) : PositiveMinimizes S p x := by
  refine ⟨(mem_positive_domain S x).mpr
    ⟨hx.1,negative_denominator_positive S p x hx.1 hn⟩,?_⟩
  intro y hy
  exact hx.2 y ((mem_positive_domain S y).mp hy).1

theorem full_positive_same_minimum (S : Family α) (p : StoredParameter) (x y : α)
    (hx : FullMinimizes S p x) (hy : PositiveMinimizes S p y) (hxp : 0<S.B x) :
    rawResidual S p x=rawResidual S p y :=
  le_antisymm (hx.2 y ((mem_positive_domain S y).mp hy.1).1)
    (hy.2 x ((mem_positive_domain S x).mpr ⟨hx.1,hxp⟩))

/-- With a trivial member present, the raw residual is min{0,F+}. -/
theorem full_minimum_with_zero (S : Family α) (p : StoredParameter) (x y : α)
    (hx : FullMinimizes S p x) (hy : PositiveMinimizes S p y)
    (hz : ∃ z ∈ S.domain, S.B z=0) :
    rawResidual S p x=min 0 (rawResidual S p y) := by
  obtain ⟨z,hz,hBz⟩ := hz
  have hzero := zero_member_residual S p z hz hBz
  have hxzero : rawResidual S p x≤0 := by have h := hx.2 z hz; omega
  by_cases hBx : S.B x=0
  · have he := zero_member_residual S p x hx.1 hBx
    have hyzero : 0≤rawResidual S p y := by
      have h := hx.2 y ((mem_positive_domain S y).mp hy.1).1
      omega
    rw [he,min_eq_left hyzero]
  · have hxp : 0<S.B x := by have h := S.denominator_nonnegative x hx.1; omega
    have he := full_positive_same_minimum S p x y hx hy hxp
    rw [← he,min_eq_right hxzero]

/-- Without a trivial member, the full and positive minima are identical. -/
theorem full_minimum_without_zero (S : Family α) (p : StoredParameter) (x y : α)
    (hx : FullMinimizes S p x) (hy : PositiveMinimizes S p y)
    (hz : ¬ ∃ z ∈ S.domain, S.B z=0) : rawResidual S p x=rawResidual S p y := by
  have hp : 0<S.B x := by
    have hb := S.denominator_nonnegative x hx.1
    have hn : S.B x≠0 := fun he => hz ⟨x,hx.1,he⟩
    omega
  exact full_positive_same_minimum S p x y hx hy hp

theorem full_minimum_empty_positive (S : Family α) (p : StoredParameter) (x : α)
    (hx : FullMinimizes S p x) (he : positiveDomain S=[]) : rawResidual S p x=0 := by
  have hb := S.denominator_nonnegative x hx.1
  have hz : S.B x=0 := by
    by_contra hn
    have hpos : 0<S.B x := by omega
    have hm := (mem_positive_domain S x).mpr ⟨hx.1,hpos⟩
    rw [he] at hm
    exact List.not_mem_nil hm
  exact zero_member_residual S p x hx.1 hz

/-- This is the precise false-zero mechanism: the full minimum may be zero
while every positive-denominator residual is strictly positive. -/
theorem trivial_member_masks_strictly_positive_residuals (S : Family α) (p : StoredParameter)
    (x : α) (hx : FullMinimizes S p x) (hz : ∃ z ∈ S.domain,S.B z=0)
    (hpos : ∀ y ∈ positiveDomain S,0<rawResidual S p y) : rawResidual S p x=0 := by
  obtain ⟨z,hz,hBz⟩ := hz
  have hzero := zero_member_residual S p z hz hBz
  have hxzero : rawResidual S p x≤0 := by have h := hx.2 z hz; omega
  by_cases hBx : S.B x=0
  · exact zero_member_residual S p x hx.1 hBx
  · have hxp : 0<S.B x := by have h := S.denominator_nonnegative x hx.1; omega
    have hn := hpos x ((mem_positive_domain S x).mpr ⟨hx.1,hxp⟩)
    omega

end Paper2Math.BlossomNewton
