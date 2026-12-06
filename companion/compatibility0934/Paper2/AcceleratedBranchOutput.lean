import Paper2.StrongBranchRAM
import Paper2.CompleteBranchBitBounds
import Paper2.FirstEndpointSolverCost
import Paper2.StandardBranchCertificate

/-! The accelerated branch interface returns the parameter stored by the
counted loop together with the witness selected by that loop. -/
namespace Paper2

/-- A successful exit returns a parameter in the existing execution trace,
including immediate exits and zero exits on a reflected trial. -/
theorem stored_loop_output_in_execution (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) (x : BranchPoint G j)
    (out : StoredParameter × BranchPoint G j)
    (hout : storedBranchLoop engine G ha j hne fuel p x = some out) :
    out.1 ∈ storedExecutionParameters engine G ha j hne fuel p x := by
  induction fuel generalizing p x with
  | zero => simp [storedBranchLoop] at hout
  | succ fuel ih =>
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · simp only [storedBranchLoop,hz,ite_true,Option.some.injEq] at hout
      rw [← hout]
      exact List.mem_cons_self
    · simp only [storedBranchLoop,hz,ite_false] at hout
      simp only [storedExecutionParameters,hz,ite_false]
      apply List.mem_cons_of_mem
      cases hs : storedBranchStep engine G ha j hne p x with
      | stop r y =>
        rw [hs] at hout
        cases hout
        apply List.mem_append_left
        unfold storedBranchStep at hs
        unfold storedStepQueries
        dsimp only at hs ⊢
        split at hs <;> rename_i hq
        · cases hs
          simp [hq]
        · split at hs
          · cases hs
            simp [hq]
          · split at hs <;> cases hs
      | advance r y =>
        rw [hs] at hout
        exact List.mem_append_right _ (ih r y hout)

namespace BranchRAM

/-- Literal return of the counted loop's final pair and shore. -/
def solveWithOutput {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) :
    Option (StoredParameter × OracleRAM.CountedShore n) × Nat :=
  let first := model.solve zeroStoredParameter
  match hs : first.1 with
  | none => (none,first.2+3)
  | some U =>
    let x₀ := pointOfResult G ha j model zeroStoredParameter U hs
    let hne : ∃ W, BranchDomain G j W := ⟨x₀.erase.val,x₀.feasible⟩
    let p := standardBranchParameter G ha j x₀.erase.val x₀.feasible
    let x := certifiedOracle G ha j model hne p
    let fuel := fuelCounted G
    let out := loop G ha j model hne fuel.1 p x.1
    (out.1.map (fun result => (result.1,result.2.shore)),first.2+
      2*(OracleRAM.branchScalarsCounted G j x₀.shore).2+x.2+out.2+fuel.2+10)

theorem solve_with_output_projection {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j) :
    ((solveWithOutput G ha j model).1.map Prod.snd,(solveWithOutput G ha j model).2) =
      solve G ha j model := by
  unfold solveWithOutput solve
  dsimp only
  split <;> split
  · rfl
  · grind
  · grind
  · rename_i U hU V hV
    have he := Option.some.inj (hU.symm.trans hV)
    subst V
    simp only [Option.map_map,Function.comp_def]

theorem solve_with_output_none_iff {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j) :
    (solveWithOutput G ha j model).1 = none ↔ ¬ ∃ U, BranchDomain G j U := by
  have h := solve_refines G ha j model
  rw [← solve_with_output_projection] at h
  rw [← executable_branch_solver_none_iff G ha j,← h]
  simp

/-- The same return supplies an attained minimum, a positive-denominator
integer pair and bounds on its actual unreduced coordinates. -/
theorem solve_with_output_certificate {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j) (q : StoredParameter)
    (V : OracleRAM.CountedShore n) (h : (solveWithOutput G ha j model).1 = some (q,V)) :
    BranchDomain G j (OracleRAM.shoreValue V) ∧
      q.value = branchRatio G j (OracleRAM.shoreValue V) ∧
      (∀ W, BranchDomain G j W → q.value ≤ branchRatio G j W) ∧
      0 < q.denominator ∧ signedBitLength q.numerator ≤ strongBranchIntegerBits G ∧
      magnitudeBitLength (q.denominator : Int) ≤ strongBranchIntegerBits G := by
  unfold solveWithOutput at h
  dsimp only at h
  simp only [fuel_counted_value] at h
  split at h
  · cases h
  · rename_i U hs
    let x₀ := pointOfResult G ha j model zeroStoredParameter U hs
    let hne : ∃ W, BranchDomain G j W := ⟨x₀.erase.val,x₀.feasible⟩
    let p := standardBranchParameter G ha j x₀.erase.val x₀.feasible
    let x := certifiedOracle G ha j model hne p
    obtain ⟨out, ho, he⟩ := Option.map_eq_some_iff.mp h
    change (out.1,out.2.shore) = (q,V) at he
    cases he
    have hl := loop_refines G ha j model hne (strongBranchFuel G) p x.1
    change (loop G ha j model hne (strongBranchFuel G) p x.1).1 = some out at ho
    rw [ho] at hl
    have hy := certified_oracle_refines G ha j model hne p
    rw [hy] at hl
    have hr : storedBranchLoop executableCutEngine G ha j hne (strongBranchFuel G) p
        (certifiedBranchOracle executableCutEngine G ha j hne p) = some (out.1,out.2.erase) :=
      hl.symm
    have hopt := stored_branch_loop_some_correct executableCutEngine G ha j hne _ p _
      (certified_branch_oracle_minimizes executableCutEngine G ha j hne p)
      (stored_branch_initial_nonpositive executableCutEngine G ha j hne x₀.erase) _ hr
    have hm := stored_loop_output_in_execution executableCutEngine G ha j hne _ p _ _ hr
    have hb := all_execution_parameter_bits executableCutEngine G ha j hne x₀.erase.val
      x₀.feasible out.1 hm
    refine ⟨out.2.feasible,?_,?_,out.1.denominator_pos,hb⟩
    · simpa only [fractional_branch_ratio_identity,Point.erase] using hopt.2.1
    · intro W hW
      simpa only [fractional_branch_ratio_identity] using
        hopt.2.2 W ((mem_branch_shores G j W).mpr hW)

theorem solve_with_output_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j) :
    (solveWithOutput G ha j model).2 ≤ solverBudget (strongBranchFuel G) model.operationBound
      (OracleRAM.scalarBudget n G.support.length model.readBound) := by
  have h := solve_operations G ha j model
  rwa [← solve_with_output_projection] at h

/-- The model used by the full density computation selects exactly this shore
and incurs exactly this charge when the branch interface exposes its pair. -/
theorem concrete_output_projection {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) :
    let model := DensityRAM.concreteResidualModel G j
    ((solveWithOutput G ha j model).1.map Prod.snd,(solveWithOutput G ha j model).2) =
      solve G ha j model := solve_with_output_projection G ha j _

/-- Feeding the projected return to the production shore materializer gives
the same stored membership table and complete measured charge. -/
theorem materialized_output_projection {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) :
    let run := solveWithOutput G ha j (DensityRAM.concreteResidualModel G j)
    StoredDensityRAM.storeResult ⟨run.1.map Prod.snd,run.2⟩ =
      StoredDensityRAM.measuredBranches G ha (DensityRAM.concreteResidualModel G) j := by
  let model := DensityRAM.concreteResidualModel G j
  exact congrArg (fun w : Option (OracleRAM.CountedShore n) × Nat =>
    StoredDensityRAM.storeResult ⟨w.1,w.2⟩) (solve_with_output_projection G ha j model)

/-- The four-branch caller materializes the projected shore, including its
preparation charge. Its reconstruction and candidate list consume that shore. -/
def projectedConcreteBranches {n : Nat} (G : CompactInstance n) (ha : Active G) :
    GlobalCost.MeasuredBranchSolver n := fun j =>
  let run := solveWithOutput G ha j (DensityRAM.concreteResidualModel G j)
  StoredDensityRAM.storeResult ⟨run.1.map Prod.snd,run.2⟩

theorem projected_concrete_branches_eq {n : Nat} (G : CompactInstance n) (ha : Active G) :
    projectedConcreteBranches G ha =
      StoredDensityRAM.measuredBranches G ha (DensityRAM.concreteResidualModel G) :=
  funext (materialized_output_projection G ha)

theorem projected_four_branch_candidates {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hs : BranchSolverCorrect G (GlobalCost.semanticBranches (projectedConcreteBranches G ha))) :
    FirstEndpointRAM.branchCandidates G ha (projectedConcreteBranches G ha) hs densityBranches =
      FirstEndpointRAM.branchCandidates G ha
        (StoredDensityRAM.measuredBranches G ha (DensityRAM.concreteResidualModel G))
        (StoredDensityRAM.measured_branches_correct G ha (DensityRAM.concreteResidualModel G))
        densityBranches := by
  revert hs
  rw [projected_concrete_branches_eq]
  intro hs
  rfl

end BranchRAM
end Paper2
