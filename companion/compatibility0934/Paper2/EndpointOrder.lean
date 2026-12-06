import Paper2.EndpointAlgebra
import Init.Data.Rat.Lemmas

/-!
Scalar fixed-shore density comparisons.

These are semantic rational statements. They do not specify an executable
fraction implementation or prove an operation count. The graph interpretation
of the scalar parameters is a separate obligation.
-/

namespace Paper2

open scoped Rat

/-- The scalar density at a selected boundary total. -/
def scalarDensity (s e x : Int) : Rat :=
  (2 * (e + x)) /. (s + x - 1)

/-- The manuscript's admissibility lower bound makes the denominator positive. -/
theorem scalar_denominator_pos {s x : Int} (h : 3 ≤ s + x) :
    0 < s + x - 1 := by
  omega

/-- Exact comparison of two integer fractions with positive denominators. -/
theorem positive_fractions_le_iff (n₁ n₂ d₁ d₂ : Int)
    (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    n₁ /. d₁ ≤ n₂ /. d₂ ↔ n₁ * d₂ ≤ n₂ * d₁ := by
  rw [Rat.le_iff_sub_nonneg,
    Rat.divInt_sub_divInt _ _ (Int.ne_of_gt h₂) (Int.ne_of_gt h₁),
    Rat.divInt_nonneg_iff_of_pos_right (Int.mul_pos h₂ h₁)]
  omega

/-- Scalar density comparison is precisely the corresponding cross product. -/
theorem scalar_density_le_iff (s e a b : Int)
    (ha : 3 ≤ s + a) (hb : 3 ≤ s + b) :
    scalarDensity s e a ≤ scalarDensity s e b ↔
      (e + a) * (s + b - 1) ≤ (e + b) * (s + a - 1) := by
  rw [scalarDensity, scalarDensity,
    positive_fractions_le_iff _ _ _ _
      (scalar_denominator_pos ha) (scalar_denominator_pos hb)]
  grind

/-- The density is nondecreasing in its admissible denominator domain
when the constant difference numerator is nonnegative. -/
theorem scalar_density_mono (s e a b : Int)
    (ha : 3 ≤ s + a) (hb : 3 ≤ s + b)
    (hab : a ≤ b) (hs : e + 1 ≤ s) :
    scalarDensity s e a ≤ scalarDensity s e b := by
  apply (scalar_density_le_iff s e a b ha hb).mpr
  have hprod : 0 ≤ (b - a) * (s - e - 1) :=
    Int.mul_nonneg (by omega) (by omega)
  have hid := endpoint_cross_identity s e a b
  omega

/-- The density is nonincreasing in its admissible denominator domain
when the constant difference numerator is nonpositive. -/
theorem scalar_density_antitone (s e a b : Int)
    (ha : 3 ≤ s + a) (hb : 3 ≤ s + b)
    (hab : a ≤ b) (hs : s ≤ e + 1) :
    scalarDensity s e b ≤ scalarDensity s e a := by
  apply (scalar_density_le_iff s e b a hb ha).mpr
  have hprod : (b - a) * (s - e - 1) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have hid := endpoint_cross_identity s e a b
  omega

/-- At the zero-slope parameter value, every defined scalar density agrees. -/
theorem scalar_density_constant (s e a b : Int)
    (ha : 3 ≤ s + a) (hb : 3 ≤ s + b) (hs : s = e + 1) :
    scalarDensity s e a = scalarDensity s e b := by
  apply Rat.le_antisymm
  · apply (scalar_density_le_iff s e a b ha hb).mpr
    have hid := endpoint_cross_identity s e a b
    have hz : s - e - 1 = 0 := by omega
    rw [hz, Int.mul_zero] at hid
    omega
  · apply (scalar_density_le_iff s e b a hb ha).mpr
    have hid := endpoint_cross_identity s e b a
    have hz : s - e - 1 = 0 := by omega
    rw [hz, Int.mul_zero] at hid
    omega

/-- The exact consecutive-total difference formula on the positive-denominator
domain used by the manuscript. -/
theorem scalar_density_step_difference (s e x : Int) (hx : 3 ≤ s + x) :
    scalarDensity s e (x + 1) - scalarDensity s e x =
      (2 * (s - e - 1)) /. ((s + x) * (s + x - 1)) := by
  unfold scalarDensity
  rw [Rat.divInt_sub_divInt _ _ (by omega) (by omega)]
  have hn : 2 * (e + (x + 1)) * (s + x - 1) -
      2 * (e + x) * (s + (x + 1) - 1) = 2 * (s - e - 1) := by
    grind
  rw [hn]
  have hd : (s + (x + 1) - 1) * (s + x - 1) =
      (s + x) * (s + x - 1) := by
    grind
  rw [hd]

end Paper2
