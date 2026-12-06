import Paper2.StandardRunTrace
import Paper2.StandardBranchFuel
import Paper2.WYZRunBound

/-!
Appendix A's actual standard solver with support-only fuel. Correctness of a
zero exit and independent finite termination were proved before invoking the
WYZ dimension theorem. The bound here prevents any fuel-exhaustion outcome.
-/
namespace Paper2

theorem standard_stored_strong_termination (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p : StoredParameter)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value
      (certifiedBranchOracle engine G ha j hne p).val ≤ 0) :
    ∃ out, standardStoredLoop engine G ha j hne (standardBranchFuel G) p = some out ∧
      Fractional.OptimalRatio (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
        out.1.value out.2.val := by
  cases he : standardStoredLoop engine G ha j hne (standardBranchFuel G) p with
  | none =>
    obtain ⟨states,hr,hl⟩ := standard_stored_loop_none_produces_run
      engine G ha j hne _ p hn he
    have hb := WYZ.branch_standard_run_dimension_bound G ha j p.value states hr
    unfold standardBranchFuel WYZ.standardDimensionBound at *
    omega
  | some out =>
    exact ⟨out,rfl,standard_stored_loop_some_correct engine G ha j hne _ p out he⟩

def strongStandardBranchSolver (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    Option (StoredParameter × Shore n) :=
  standardBranchSolveWithFuel engine G ha j (standardBranchFuel G)

theorem strong_standard_branch_nonempty (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) :
    ∃ out, strongStandardBranchSolver engine G ha j = some out := by
  cases hs : branchResidualSolve engine G j 0 1 with
  | none => exact False.elim ((branch_residual_solve_none_iff engine G ha j 0 1).mp hs hne)
  | some U =>
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let p := initialStandardParameter G ha j U hU
    have hn := Rat.le_of_lt (standard_initial_negative engine G ha j hne ⟨U,hU⟩)
    obtain ⟨out,ho,_⟩ := standard_stored_strong_termination engine G ha j hne p hn
    refine ⟨(out.1,out.2.val),?_⟩
    unfold strongStandardBranchSolver
    rw [standard_branch_with_fuel_initial engine G ha j _ U hs]
    change (standardStoredLoop engine G ha j hne (standardBranchFuel G) p).map _ = _
    rw [ho]
    rfl

theorem strong_standard_branch_none_iff (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    strongStandardBranchSolver engine G ha j = none ↔ ¬ ∃ U, BranchDomain G j U := by
  constructor
  · intro hnone hne
    obtain ⟨out,hout⟩ := strong_standard_branch_nonempty engine G ha j hne
    rw [hnone] at hout
    cases hout
  · intro hn
    have hs := (branch_residual_solve_none_iff engine G ha j 0 1).mpr hn
    exact standard_branch_with_fuel_empty engine G ha j _ hs

theorem strong_standard_branch_correct (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (out : StoredParameter × Shore n) (hout : strongStandardBranchSolver engine G ha j = some out) :
    BranchDomain G j out.2 ∧ out.1.value = branchRatio G j out.2 ∧
      ∀ U, BranchDomain G j U → out.1.value ≤ branchRatio G j U :=
  standard_branch_with_fuel_some_correct engine G ha j (standardBranchFuel G) out hout

def executableStandardBranchSolver {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) : Option (StoredParameter × Shore n) :=
  strongStandardBranchSolver executableCutEngine G ha j

theorem executable_standard_branch_none_iff {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) :
    executableStandardBranchSolver G ha j = none ↔ ¬ ∃ U, BranchDomain G j U :=
  strong_standard_branch_none_iff executableCutEngine G ha j

theorem executable_standard_branch_correct {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (out : StoredParameter × Shore n)
    (hout : executableStandardBranchSolver G ha j = some out) :
    BranchDomain G j out.2 ∧ out.1.value = branchRatio G j out.2 ∧
      ∀ U, BranchDomain G j U → out.1.value ≤ branchRatio G j U :=
  strong_standard_branch_correct executableCutEngine G ha j out hout

/-- Includes the initial feasibility query and final zero-residual query. -/
theorem standard_branch_residual_calls (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    (standardBranchQueriesWithFuel engine G ha j (standardBranchFuel G)).length ≤
      standardBranchFuel G+1 :=
  standard_branch_query_count engine G ha j (standardBranchFuel G)

theorem standard_branch_residual_calls_rate (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    (standardBranchQueriesWithFuel engine G ha j (standardBranchFuel G)).length ≤
      200*incidenceDimension G*incidenceDimension G*(incidenceDimension G).log2 := by
  have hc := standard_branch_residual_calls engine G ha j
  have hf := standard_branch_fuel_rate G
  omega

end Paper2
