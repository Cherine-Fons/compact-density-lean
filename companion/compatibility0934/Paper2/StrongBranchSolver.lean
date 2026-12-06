import Paper2.StoredExecutionBounds
import Paper2.DKNVGeometricBound
import Paper2.ExecutableResidualOracle

/-! The specialized accelerated branch theorem, including concrete executable
residual queries and a stopping budget depending only on support dimensions. -/
namespace Paper2

def strongBranchFuel {n : Nat} (G : CompactInstance n) : Nat :=
  DKNV.twoStepDimensionBound (incidenceDimension G)+1

theorem stored_advance_run_dimension_bound (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p : StoredParameter) (x : BranchPoint G j)
    (states : List (StoredBranchState G j))
    (hrun : StoredAdvanceRun engine G ha j hne p x states) :
    states.length ≤ DKNV.twoStepDimensionBound (incidenceDimension G) := by
  obtain ⟨ρ,hroot⟩ := branch_residual_root_exists engine G ha j hne
  have hdim := stored_trace_vector_dimensions G j ρ states
  have hpos := stored_run_potentials_positive engine G ha j hne p x states hrun ρ hroot
  have hchain := stored_run_two_step_chain engine G ha j hne p x states hrun ρ hroot
  have hdots := stored_trace_dot_identity G j ρ states
  have hp : ∀ row ∈ storedTraceVectors G j ρ states,
      0 < DKNV.ternaryDot (DKNV.branchPotentialWeights G j ρ) row := by
    intro row hr
    apply hpos
    rw [← hdots]
    exact List.mem_map.mpr ⟨row,hr,rfl⟩
  have hb := DKNV.ternary_two_step_sequence_length_bound (incidenceDimension G)
    (by unfold incidenceDimension; omega) (DKNV.branchPotentialWeights G j ρ)
    (storedTraceVectors G j ρ states) (DKNV.branch_potential_weights_length G j ρ)
    (DKNV.branch_potential_weights_nonnegative G j ρ)
    (fun row hr => (hdim row hr).1) (fun row hr => (hdim row hr).2) hp (by rw [hdots]; exact hchain)
  simpa only [storedTraceVectors,List.length_map] using hb

/-- This is termination of the actual integer-pair loop with support-only fuel. -/
theorem stored_branch_strong_termination (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p : StoredParameter) (x : BranchPoint G j)
    (hx : Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) p.value x.val)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≤ 0) :
    ∃ out, storedBranchLoop engine G ha j hne (strongBranchFuel G) p x = some out ∧
      Fractional.OptimalRatio (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
        out.1.value out.2.val := by
  cases he : storedBranchLoop engine G ha j hne (strongBranchFuel G) p x with
  | none =>
    obtain ⟨states,hr,hl⟩ := stored_loop_none_produces_run engine G ha j hne _ p x hx hn he
    have hb := stored_advance_run_dimension_bound engine G ha j hne p x states hr
    unfold strongBranchFuel at hl
    omega
  | some out => exact ⟨out,rfl,stored_branch_loop_some_correct engine G ha j hne _ p x hx hn out he⟩

def strongBranchSolver (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) : Option (Shore n) :=
  match hs : branchResidualSolve engine G j 0 1 with
  | none => none
  | some U =>
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let hne : ∃ W, BranchDomain G j W := ⟨U,hU⟩
    let p := standardBranchParameter G ha j U hU
    let x := certifiedBranchOracle engine G ha j hne p
    (storedBranchLoop engine G ha j hne (strongBranchFuel G) p x).map (fun out => out.2.val)

theorem strong_branch_solver_none_iff (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    strongBranchSolver engine G ha j = none ↔ ¬ ∃ U, BranchDomain G j U := by
  unfold strongBranchSolver
  split
  · rename_i hs
    have hn := (branch_residual_solve_none_iff engine G ha j 0 1).mp hs
    simp [hn]
  · rename_i U hs
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let hne : ∃ W, BranchDomain G j W := ⟨U,hU⟩
    let p := standardBranchParameter G ha j U hU
    let x := certifiedBranchOracle engine G ha j hne p
    obtain ⟨out,ho,_⟩ := stored_branch_strong_termination engine G ha j hne p x
      (certified_branch_oracle_minimizes engine G ha j hne p)
      (stored_branch_initial_nonpositive engine G ha j hne ⟨U,hU⟩)
    change (storedBranchLoop engine G ha j hne (strongBranchFuel G) p x).map _ = none ↔ _
    rw [ho]
    simp only [Option.map_some,Option.some_ne_none,false_iff]
    exact fun hn => hn hne

theorem strong_branch_solver_correct (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (U : Shore n)
    (h : strongBranchSolver engine G ha j = some U) :
    BranchDomain G j U ∧ ∀ V, BranchDomain G j V → branchRatio G j U ≤ branchRatio G j V := by
  unfold strongBranchSolver at h
  split at h
  · cases h
  · rename_i W hs
    let hW := (branch_residual_solve_correct engine G ha j 0 1 W hs).1
    let hne : ∃ V, BranchDomain G j V := ⟨W,hW⟩
    let p := standardBranchParameter G ha j W hW
    let x := certifiedBranchOracle engine G ha j hne p
    obtain ⟨out,ho,hopt⟩ := stored_branch_strong_termination engine G ha j hne p x
      (certified_branch_oracle_minimizes engine G ha j hne p)
      (stored_branch_initial_nonpositive engine G ha j hne ⟨W,hW⟩)
    change (storedBranchLoop engine G ha j hne (strongBranchFuel G) p x).map _ = some U at h
    rw [ho] at h
    have he : out.2.val = U := by simpa only [Option.map_some,Option.some.injEq] using h
    subst U
    refine ⟨out.2.property,?_⟩
    intro V hV
    have hv := hopt.2.2 V ((mem_branch_shores G j V).mpr hV)
    rw [hopt.2.1] at hv
    simpa only [fractional_branch_ratio_identity] using hv

/-- This public entrypoint uses the concrete parity/cut/FIFO-flow implementation. -/
def executableBranchSolver {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) : Option (Shore n) := strongBranchSolver executableCutEngine G ha j

theorem executable_branch_solver_none_iff {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) :
    executableBranchSolver G ha j = none ↔ ¬ ∃ U, BranchDomain G j U :=
  strong_branch_solver_none_iff executableCutEngine G ha j

theorem executable_branch_solver_correct {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n)
    (h : executableBranchSolver G ha j = some U) :
    BranchDomain G j U ∧ ∀ V, BranchDomain G j V → branchRatio G j U ≤ branchRatio G j V :=
  strong_branch_solver_correct executableCutEngine G ha j U h

theorem strong_branch_fuel_formula {n : Nat} (G : CompactInstance n) :
    strongBranchFuel G = 2*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)+1 := by
  unfold strongBranchFuel DKNV.twoStepDimensionBound DKNV.geometricDimensionBound
  grind

end Paper2
