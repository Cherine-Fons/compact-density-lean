import Paper2Math.RealCoverBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A finite nonnegative probability mixture attains a common upper bound only
when every positively weighted component attains that bound. -/
noncomputable section
open scoped BigOperators
namespace Paper2Math

theorem probability_maximum_saturated {I : Type*} [Fintype I] [DecidableEq I]
    (p d : I → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hd : ∀ i, d i ≤ 1) (hmean : ∑ i, p i * d i = 1)
    (i : I) (hip : 0 < p i) : d i = 1 := by
  have hnon : ∀ j, 0 ≤ p j * (1 - d j) :=
    fun j => mul_nonneg (hp0 j) (sub_nonneg.mpr (hd j))
  have hzero : ∑ j, p j * (1 - d j) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1, hmean, sub_self]
  have hle : p i * (1 - d i) ≤ ∑ j, p j * (1 - d j) :=
    Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
  have heq : p i * (1 - d i) = 0 := by
    rw [hzero] at hle
    exact le_antisymm hle (hnon i)
  have hd0 := (mul_eq_zero.mp heq).resolve_left (ne_of_gt hip)
  linarith

/-- Zero-weight components can be replaced by any valid object without
changing any expected value. -/
theorem probability_zero_component_replacement {I : Type*} [Fintype I]
    (p a b : I → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hpos : ∀ i, 0 < p i → a i = b i) :
    (∑ i, p i * a i) = ∑ i, p i * b i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 < p i
  · rw [hpos i h]
  · have hz : p i = 0 := le_antisymm (le_of_not_gt h) (hp0 i)
    simp [hz]

end Paper2Math
