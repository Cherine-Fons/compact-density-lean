import Paper2.AtomicResidualSolver
import Paper2.FractionalTermination
import Paper2.BranchOptima
import Paper2.UnreducedParameters

/-! The concrete residual-cut oracle supplies every premise of the finite
fractional algorithm on the manuscript's actual four fixed branch domains.
The finite-domain fuel below is a correctness reference, not a strong bound. -/
namespace Paper2

def rationalBranchC {n : Nat} (G : CompactInstance n) (j : DensityBranch) (U : Shore n) : Rat :=
  (branchC G j U : Rat)
def rationalBranchH {n : Nat} (G : CompactInstance n) (j : DensityBranch) (U : Shore n) : Rat :=
  (branchH G j U : Rat)

theorem stored_parameter_value_mul (p : StoredParameter) :
    p.value*(p.denominator : Rat) = (p.numerator : Rat) := by
  unfold StoredParameter.value
  rw [Rat.divInt_eq_div]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr p.denominator_pos))

theorem cleared_residual_rational_identity {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (p : StoredParameter) (U : Shore n) :
    Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value U *
      (p.denominator : Rat) = (clearedResidual G j p.numerator p.denominator U : Rat) := by
  have hv := stored_parameter_value_mul p
  unfold Fractional.residual rationalBranchC rationalBranchH clearedResidual
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]
  grind

theorem cleared_residual_order_iff {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (p : StoredParameter) (U W : Shore n) :
    clearedResidual G j p.numerator p.denominator U ≤
        clearedResidual G j p.numerator p.denominator W ↔
      Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value U ≤
        Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value W := by
  rw [← Rat.intCast_le_intCast,← cleared_residual_rational_identity,← cleared_residual_rational_identity]
  constructor
  · intro h
    exact Rat.le_of_mul_le_mul_right h (Rat.natCast_pos.mpr p.denominator_pos)
  · intro h
    exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.natCast_pos.mpr p.denominator_pos))

def parameterFromRat (δ : Rat) : StoredParameter := ⟨δ.num,δ.den,δ.den_pos⟩

theorem parameter_from_rat_value (δ : Rat) : (parameterFromRat δ).value = δ :=
  Rat.num_divInt_den δ

def branchOracleShore (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (δ : Rat) : Shore n :=
  (branchResidualSolve engine G j δ.num δ.den).getD (fun _ => false)

theorem branch_oracle_exact_minimizer (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (δ : Rat) :
    Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
      δ (branchOracleShore engine G j δ) := by
  cases hs : branchResidualSolve engine G j δ.num δ.den with
  | none => exact False.elim ((branch_residual_solve_none_iff engine G ha j _ _).mp hs hne)
  | some U =>
    have hu := branch_residual_solve_correct engine G ha j _ _ U hs
    simp only [branchOracleShore,hs,Option.getD_some]
    refine ⟨(mem_branch_shores G j U).mpr hu.1,?_⟩
    intro W hW
    have hm := (cleared_residual_order_iff G j (parameterFromRat δ) U W).mp
      (hu.2 W ((mem_branch_shores G j W).mp hW))
    simpa only [parameter_from_rat_value] using hm

theorem branch_positive_rational_denominators {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) :
    Fractional.PositiveDenominators (branchShores G j) (rationalBranchH G j) := by
  intro U hU
  exact Rat.intCast_pos.mpr (branch_denominator_pos G ha j U ((mem_branch_shores G j U).mp hU))

theorem fractional_branch_ratio_identity {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) :
    Fractional.ratio (rationalBranchC G j) (rationalBranchH G j) U = branchRatio G j U := by
  exact (Rat.divInt_eq_div _ _).symm

def finiteBranchSolver (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) : Option (Rat × Shore n) :=
  match branchResidualSolve engine G j 0 1 with
  | none => none
  | some _ => Fractional.finiteLookAheadSolver (branchShores G j)
      (rationalBranchC G j) (rationalBranchH G j) (branchOracleShore engine G j)

theorem finite_branch_solver_returns_optimum (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) :
    ∃ p, finiteBranchSolver engine G j = some p ∧ BranchDomain G j p.2 ∧
      p.1 = branchRatio G j p.2 ∧ ∀ W, BranchDomain G j W → p.1 ≤ branchRatio G j W := by
  cases hz : branchResidualSolve engine G j 0 1 with
  | none => exact False.elim ((branch_residual_solve_none_iff engine G ha j _ _).mp hz hne)
  | some U =>
    have hs := branch_oracle_exact_minimizer engine G ha j hne
    obtain ⟨p,hp,hopt⟩ := Fractional.finite_look_ahead_solver_correct (branchShores G j)
      (rationalBranchC G j) (rationalBranchH G j) (branch_positive_rational_denominators G ha j)
      (branchOracleShore engine G j) hs
    refine ⟨p,by simpa only [finiteBranchSolver,hz] using hp,
      (mem_branch_shores G j p.2).mp hopt.1,?_,?_⟩
    · simpa only [fractional_branch_ratio_identity] using hopt.2.1
    · intro W hW
      simpa only [fractional_branch_ratio_identity] using
        hopt.2.2 W ((mem_branch_shores G j W).mpr hW)

theorem finite_branch_solver_none_iff (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    finiteBranchSolver engine G j = none ↔ ¬ ∃ U, BranchDomain G j U := by
  constructor
  · intro hn hne
    obtain ⟨p,hp,_⟩ := finite_branch_solver_returns_optimum engine G ha j hne
    simp [hn] at hp
  · intro hn
    have hz := (branch_residual_solve_none_iff engine G ha j 0 1).mpr hn
    simp [finiteBranchSolver,hz]

/-- Every returned branch shore is an exact original-endpoint maximizer. -/
theorem finite_branch_solver_endpoint_maximum (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (p : Rat × Shore n)
    (hp : finiteBranchSolver engine G j = some p) :
    BranchDomain G j p.2 ∧ ∀ W, BranchDomain G j W →
      branchOriginalValue G j W ≤ branchOriginalValue G j p.2 := by
  have hne : ∃ U, BranchDomain G j U := by
    apply Classical.byContradiction
    intro h
    have hn := (finite_branch_solver_none_iff engine G ha j).mpr h
    simp [hn] at hp
  obtain ⟨q,hq,hdom,hr,hmin⟩ := finite_branch_solver_returns_optimum engine G ha j hne
  have he : q = p := by rw [hp] at hq; exact Option.some.inj hq.symm
  subst q
  refine ⟨hdom,(branch_minimizer_iff_maximizer G ha j p.2 hdom).mp ?_⟩
  intro W hW
  rw [← hr]
  exact hmin W hW

end Paper2
