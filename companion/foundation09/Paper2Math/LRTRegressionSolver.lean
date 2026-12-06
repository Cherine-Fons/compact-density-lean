import Paper2Math.LRTRegression

/-! Nonvacuous solver conclusions and the reflected-zero counterexample.
All statements are kernel proofs; none is a native solver execution claim. -/
namespace Paper2Math.LRTRegression
open Paper2 Paper2.WholeClass
open scoped Rat

theorem triangle_solver_returns_negative :
    ∃ p, LRTWholeClass.solve triangle 2 1 = some p ∧ 2*B triangle p-A triangle p = -2 := by
  cases hs : LRTWholeClass.solve triangle 2 1 with
  | none =>
    exact False.elim ((LRTWholeClass.solve_none_iff triangle 2 1).mp hs
      ⟨triangleAll,triangle_all_odd⟩)
  | some p => exact ⟨p,rfl,triangle_solver_residual p hs⟩

theorem seven_is_initial_minimizer : ∀ p, OddPair cycleUnion p →
    2*B cycleUnion seven-A cycleUnion seven ≤ 2*B cycleUnion p-A cycleUnion p := by
  intro p _
  have h := cycle_union_residual_two_lower p
  rw [seven_values.1,seven_values.2]
  exact h

theorem seven_standard_reflection : ratio cycleUnion seven = 7 /. 3 ∧
    2*ratio cycleUnion seven-2 = 8 /. 3 := by
  have hr : ratio cycleUnion seven = 7 /. 3 := by decide
  refine ⟨hr, ?_⟩
  rw [hr]
  norm_num [Rat.divInt_eq_div]

theorem cycle_union_initial_residual (p : Pair cycleUnion)
    (hp : LRTWholeClass.solve cycleUnion 2 1 = some p) :
    2*B cycleUnion p-A cycleUnion p = -2 := by
  have hd : degreeBound cycleUnion ≤ 2 /. 1 := by rw [cycle_union_degree]; decide
  have hc := LRTWholeClass.solve_correct cycleUnion cycle_union_active 2 1 (by decide) hd p hp
  have hl := cycle_union_residual_two_lower p
  have hu := hc.2 seven seven_odd
  rw [seven_values.1,seven_values.2] at hu
  omega

theorem cycle_union_solver_returns_negative :
    ∃ p, LRTWholeClass.solve cycleUnion 2 1 = some p ∧
      2*B cycleUnion p-A cycleUnion p = -2 := by
  cases hs : LRTWholeClass.solve cycleUnion 2 1 with
  | none =>
    exact False.elim ((LRTWholeClass.solve_none_iff cycleUnion 2 1).mp hs ⟨seven,seven_odd⟩)
  | some p => exact ⟨p,rfl,cycle_union_initial_residual p hs⟩

theorem reflected_positive_domain_strict (p : Pair cycleUnion) (hp : WPlus cycleUnion p) :
    0 < 8*B cycleUnion p-3*A cycleUnion p := by
  have h := cycle_union_residual_optimum_nonnegative p hp.1
  have hb := hp.2
  omega

theorem reflected_solver_zero_denominator (p : Pair cycleUnion)
    (hp : LRTWholeClass.solve cycleUnion 8 3 = some p) : WZero cycleUnion p := by
  have hd : degreeBound cycleUnion ≤ 8 /. 3 := by rw [cycle_union_degree]; decide
  have hc := LRTWholeClass.solve_correct cycleUnion cycle_union_active 8 3 (by decide) hd p hp
  have hz := reflected_query_solver_zero p hp
  rcases odd_pair_partition cycleUnion p hc.1 with hpos | hzero
  · have h := reflected_positive_domain_strict p hpos
    omega
  · exact hzero

/-- The full oracle really returns a zero-denominator pair at the rejected
reflection, although every positive-domain residual is strictly positive. -/
theorem reflected_solver_returns_trivial :
    ∃ p, LRTWholeClass.solve cycleUnion 8 3 = some p ∧ WZero cycleUnion p ∧
      8*B cycleUnion p-3*A cycleUnion p = 0 ∧ gamma cycleUnion < 8 /. 3 := by
  cases hs : LRTWholeClass.solve cycleUnion 8 3 with
  | none =>
    exact False.elim ((LRTWholeClass.solve_none_iff cycleUnion 8 3).mp hs
      ⟨trivialPair,trivial_pair_zero.1⟩)
  | some p =>
    exact ⟨p,rfl,reflected_solver_zero_denominator p hs,
      reflected_query_solver_zero p hs,reflected_query_above_optimum⟩

end Paper2Math.LRTRegression
