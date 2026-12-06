import Paper2.FixedShoreTheorem

/-!
The unrestricted algebraic identity in manuscript Lemma 8 (the label
`lem:endpoint-difference`) and its actual nonnegative integer domain.

The identity needs only the two denominators to be nonzero. Monotonicity is
stated on nonnegative boundary totals with positive shore capacity, as in the
manuscript's definition of R_U. No monotonicity across a pole on all of Z is
asserted.
-/

namespace Paper2

open scoped Rat

/-- The printed consecutive-total identity whenever both fractions are defined. -/
theorem scalar_density_step_difference_of_nonzero (s e x : Int)
    (hnext : s + x ≠ 0) (hcurrent : s + x - 1 ≠ 0) :
    scalarDensity s e (x + 1) - scalarDensity s e x =
      (2 * (s - e - 1)) /. ((s + x) * (s + x - 1)) := by
  unfold scalarDensity
  rw [Rat.divInt_sub_divInt _ _ (by omega) hcurrent]
  have hn : 2 * (e + (x + 1)) * (s + x - 1) -
      2 * (e + x) * (s + (x + 1) - 1) = 2 * (s - e - 1) := by
    grind
  rw [hn]
  congr 1
  grind

/-- A two-point version, also valid with arbitrary nonzero denominator signs. -/
theorem scalar_density_difference_of_nonzero (s e a b : Int)
    (ha : s + a - 1 ≠ 0) (hb : s + b - 1 ≠ 0) :
    scalarDensity s e b - scalarDensity s e a =
      (2 * (b - a) * (s - e - 1)) /.
        ((s + b - 1) * (s + a - 1)) := by
  unfold scalarDensity
  rw [Rat.divInt_sub_divInt _ _ hb ha]
  congr 1
  grind

/-- On the manuscript's nonnegative integer domain, a defined denominator is positive. -/
theorem boundary_total_denominator_positive (s x : Int)
    (hs : 1 ≤ s) (hx : 0 ≤ x) (hd : s + x - 1 ≠ 0) :
    0 < s + x - 1 := by omega

/-- Monotonicity on every defined nonnegative boundary total, including totals
that fail parity or the admissibility lower bound. -/
theorem scalar_density_nondecreasing_on_defined_boundary_totals (s e a b : Int)
    (hs : 1 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b)
    (hda : s + a - 1 ≠ 0) (hdb : s + b - 1 ≠ 0)
    (hslope : e + 1 ≤ s) :
    scalarDensity s e a ≤ scalarDensity s e b := by
  have hpa := boundary_total_denominator_positive s a hs ha hda
  have hpb := boundary_total_denominator_positive s b hs (by omega) hdb
  unfold scalarDensity
  rw [positive_fractions_le_iff _ _ _ _ hpa hpb]
  have hp : 0 ≤ (b - a) * (s - e - 1) :=
    Int.mul_nonneg (by omega) (by omega)
  have he := endpoint_cross_identity s e a b
  grind

/-- The decreasing case on exactly the same defined nonnegative domain. -/
theorem scalar_density_nonincreasing_on_defined_boundary_totals (s e a b : Int)
    (hs : 1 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b)
    (hda : s + a - 1 ≠ 0) (hdb : s + b - 1 ≠ 0)
    (hslope : s ≤ e + 1) :
    scalarDensity s e b ≤ scalarDensity s e a := by
  have hpa := boundary_total_denominator_positive s a hs ha hda
  have hpb := boundary_total_denominator_positive s b hs (by omega) hdb
  unfold scalarDensity
  rw [positive_fractions_le_iff _ _ _ _ hpb hpa]
  have hp : (b - a) * (s - e - 1) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have he := endpoint_cross_identity s e a b
  grind

/-- Positive graph capacities supply the domain hypothesis rather than assuming it. -/
theorem graph_defined_boundary_total_denominator_positive {n : Nat}
    (G : CompactInstance n) (U : Shore n) (hU : shoreNonempty U) (x : Int)
    (hx : 0 ≤ x) (hd : (shoreCapacity G U : Int) + x - 1 ≠ 0) :
    0 < (shoreCapacity G U : Int) + x - 1 := by
  have hs := shore_capacity_pos G U hU
  exact boundary_total_denominator_positive _ x (by omega) hx hd

/-- This witness records why the manuscript's boundary-total domain must be
retained when reading its monotonicity sentence: arbitrary integers separated
by a pole do not form one monotonicity interval. -/
theorem scalar_density_cross_pole_witness :
    scalarDensity 2 0 0 < scalarDensity 2 0 (-3) ∧
      scalarDensity 2 0 0 < scalarDensity 2 0 1 := by
  decide

end Paper2
