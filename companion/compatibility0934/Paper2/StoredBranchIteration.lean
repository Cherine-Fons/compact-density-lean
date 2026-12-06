import Paper2.SpecializedFractional
import Paper2.ParameterBitBounds
import Paper2.DKNVPotential

/-! The branch loop's real data representation: signed integer numerator and
positive natural denominator, never reduced by gcd. All tests use cleared
integer residuals, while rational arithmetic appears only in the specification. -/
namespace Paper2

abbrev BranchPoint {n : Nat} (G : CompactInstance n) (j : DensityBranch) :=
  {U : Shore n // BranchDomain G j U}

def certifiedBranchOracle (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U)
    (p : StoredParameter) : BranchPoint G j :=
  match hs : branchResidualSolve engine G j p.numerator p.denominator with
  | some U => ⟨U,(branch_residual_solve_correct engine G ha j _ _ U hs).1⟩
  | none => False.elim ((branch_residual_solve_none_iff engine G ha j _ _).mp hs hne)

theorem certified_branch_oracle_minimizes (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p : StoredParameter) :
    Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
      p.value (certifiedBranchOracle engine G ha j hne p).val := by
  unfold certifiedBranchOracle
  split
  · rename_i U hs
    have hm := branch_residual_solve_correct engine G ha j _ _ U hs
    exact ⟨(mem_branch_shores G j U).mpr hm.1,
      fun W hW => (cleared_residual_order_iff G j p U W).mp
        (hm.2 W ((mem_branch_shores G j W).mp hW))⟩
  · rename_i hs
    exact False.elim ((branch_residual_solve_none_iff engine G ha j _ _).mp hs hne)

theorem cleared_residual_zero_iff {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (p : StoredParameter) (U : Shore n) :
    clearedResidual G j p.numerator p.denominator U = 0 ↔
      Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value U = 0 := by
  rw [← Rat.intCast_eq_zero_iff,← cleared_residual_rational_identity,Rat.mul_eq_zero]
  have hn : (p.denominator : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr p.denominator_pos)
  simp [hn]

theorem cleared_residual_negative_iff {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (p : StoredParameter) (U : Shore n) :
    clearedResidual G j p.numerator p.denominator U < 0 ↔
      Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value U < 0 := by
  rw [← Rat.intCast_neg_iff,← cleared_residual_rational_identity]
  exact Rat.mul_neg_iff_of_pos_right (Rat.natCast_pos.mpr p.denominator_pos)

inductive StoredStepResult {n : Nat} (G : CompactInstance n) (j : DensityBranch) where
  | stop (parameter : StoredParameter) (witness : BranchPoint G j)
  | advance (parameter : StoredParameter) (witness : BranchPoint G j)

def storedBranchStep (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U)
    (current : StoredParameter) (x : BranchPoint G j) : StoredStepResult G j :=
  let standard := standardBranchParameter G ha j x.val x.property
  let y := certifiedBranchOracle engine G ha j hne standard
  if clearedResidual G j standard.numerator standard.denominator y.val = 0 then .stop standard y
  else
    let reflected := reflectedParameter current standard
    let z := certifiedBranchOracle engine G ha j hne reflected
    if clearedResidual G j reflected.numerator reflected.denominator z.val = 0 then .stop reflected z
    else if clearedResidual G j reflected.numerator reflected.denominator z.val < 0 then
      .advance reflected z
    else .advance standard y

def StoredNonterminal {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (p : StoredParameter) (x : BranchPoint G j) : Prop :=
  Fractional.Nonterminal (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) p.value x.val

theorem stored_branch_step_correct (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (current : StoredParameter) (x : BranchPoint G j)
    (hx : StoredNonterminal G j current x) :
    match storedBranchStep engine G ha j hne current x with
    | .stop p y => Fractional.OptimalRatio (branchShores G j)
        (rationalBranchC G j) (rationalBranchH G j) p.value y.val
    | .advance p y => StoredNonterminal G j p y ∧ p.value < current.value ∧
        rationalBranchH G j y.val < rationalBranchH G j x.val ∧
        (p = standardBranchParameter G ha j x.val x.property ∨
         p = reflectedParameter current (standardBranchParameter G ha j x.val x.property)) := by
  let standard := standardBranchParameter G ha j x.val x.property
  let y := certifiedBranchOracle engine G ha j hne standard
  let reflected := reflectedParameter current standard
  let z := certifiedBranchOracle engine G ha j hne reflected
  have hstd : standard.value = Fractional.ratio (rationalBranchC G j) (rationalBranchH G j) x.val := by
    rw [fractional_branch_ratio_identity]
    exact standard_branch_parameter_value G ha j x.val x.property
  have hy := certified_branch_oracle_minimizes engine G ha j hne standard
  have hz := certified_branch_oracle_minimizes engine G ha j hne reflected
  have hp := branch_positive_rational_denominators G ha j
  have hτ := Fractional.standard_point_decreases _ _ _ hp _ _ hx
  have hnonpos : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) standard.value y.val ≤ 0 := by
    rw [hstd] at hy ⊢
    exact Fractional.feasible_ratio_initializes _ _ _ hp x.val y.val hx.1.1 hy
  change (match (if clearedResidual G j standard.numerator standard.denominator y.val = 0 then
      StoredStepResult.stop standard y else
      if clearedResidual G j reflected.numerator reflected.denominator z.val = 0 then
        StoredStepResult.stop reflected z else
      if clearedResidual G j reflected.numerator reflected.denominator z.val < 0 then
        StoredStepResult.advance reflected z else StoredStepResult.advance standard y) with
    | .stop p y => Fractional.OptimalRatio (branchShores G j)
        (rationalBranchC G j) (rationalBranchH G j) p.value y.val
    | .advance p y => StoredNonterminal G j p y ∧ p.value < current.value ∧
        rationalBranchH G j y.val < rationalBranchH G j x.val ∧
        (p = standard ∨ p = reflected))
  by_cases hzy : clearedResidual G j standard.numerator standard.denominator y.val = 0
  · rw [ite_eq_left hzy]
    exact (Fractional.zero_residual_iff_optimal _ _ _ hp _ _ hy).mp
      ((cleared_residual_zero_iff G j standard y.val).mp hzy)
  · rw [ite_eq_right hzy]
    have hny : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) standard.value y.val < 0 := by
      have hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) standard.value y.val ≠ 0 :=
        fun h => hzy ((cleared_residual_zero_iff G j standard y.val).mpr h)
      grind
    have hynt : StoredNonterminal G j standard y := ⟨hy,hny⟩
    by_cases hzz : clearedResidual G j reflected.numerator reflected.denominator z.val = 0
    · rw [ite_eq_left hzz]
      exact (Fractional.zero_residual_iff_optimal _ _ _ hp _ _ hz).mp
        ((cleared_residual_zero_iff G j reflected z.val).mp hzz)
    · rw [ite_eq_right hzz]
      by_cases hnz : clearedResidual G j reflected.numerator reflected.denominator z.val < 0
      · rw [ite_eq_left hnz]
        have hznt : StoredNonterminal G j reflected z :=
          ⟨hz,(cleared_residual_negative_iff G j reflected z.val).mp hnz⟩
        have href : reflected.value = 2*Fractional.ratio (rationalBranchC G j)
            (rationalBranchH G j) x.val-current.value := by
          rw [reflected_parameter_value,hstd]
        refine ⟨hznt,?_,?_,Or.inr rfl⟩
        · rw [href]
          grind
        · exact Fractional.next_denominator_strict _ _ _ hp _ _ _ _ hx hznt (Or.inr href)
      · rw [ite_eq_right hnz]
        refine ⟨hynt,?_,?_,Or.inl rfl⟩
        · rw [hstd]
          exact hτ
        · exact Fractional.next_denominator_strict _ _ _ hp _ _ _ _ hx hynt (Or.inl hstd)

end Paper2
