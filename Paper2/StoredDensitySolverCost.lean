import Paper2.StoredShoreCost
import Paper2.ExecutableDensityCost
import Paper2.ExecutableOutputBits

/-!
The main density facade with an actual stored shore at its branch interface.

The accelerated branch runs once. On a successful return, its measured shore
is read once per vertex and written into a Boolean vector. The branch adapter
charges that preparation before the existing endpoint reconstruction begins.
Consequently the latter receives constant-cost indexed membership, while the
complete execution retains every preparation operation.

This is an exact refinement of the established executable facade, including
its chosen shore, boundary-count list, literal fraction and emptiness flag.
It does not strengthen the established witness constructor's deterministic
endpoint-edge convention; that separate correspondence question is recorded
in the coverage register.
-/

namespace Paper2
namespace StoredDensityRAM

open UnitCost OracleRAM

/-- A single branch return is materialized, with the branch match charged. -/
def storeResult {n : Nat} (run : Counted (Option (CountedShore n))) :
    Counted (Option (CountedShore n)) :=
  match run.value with
  | none => ⟨none, run.operations + 1⟩
  | some U =>
      let stored := StoredShoreCost.materialize U
      ⟨some (StoredShoreCost.query stored.value), run.operations + stored.operations + 1⟩

theorem store_result_value {n : Nat} (run : Counted (Option (CountedShore n))) :
    (storeResult run).value.map shoreValue = run.value.map shoreValue := by
  cases hr : run.value with
  | none => simp [storeResult, hr]
  | some U =>
      simp only [storeResult, hr, Option.map_some]
      exact congrArg some (StoredShoreCost.materialize_query_value U)

theorem store_result_reads {n : Nat} (run : Counted (Option (CountedShore n)))
    (U : CountedShore n) (hU : (storeResult run).value = some U) (v : Fin n) :
    (U v).2 = 1 := by
  cases hr : run.value with
  | none => simp [storeResult, hr] at hU
  | some V =>
      have he : StoredShoreCost.query (StoredShoreCost.materialize V).value = U := by
        simpa only [storeResult, hr, Option.some.injEq] using hU
      rw [← he]
      exact StoredShoreCost.query_operations _ v

/-- Successful returns carry an actual Boolean table, not just a read-cost claim. -/
theorem store_result_stored {n : Nat} (run : Counted (Option (CountedShore n)))
    (U : CountedShore n) (hU : (storeResult run).value = some U) :
    ∃ table : Vector Bool n, U = StoredShoreCost.query table := by
  cases hr : run.value with
  | none => simp [storeResult, hr] at hU
  | some V =>
      refine ⟨(StoredShoreCost.materialize V).value, ?_⟩
      exact (Option.some.inj (by simpa only [storeResult, hr] using hU)).symm

theorem store_result_operations {n : Nat} (run : Counted (Option (CountedShore n)))
    (D : Nat) (hD : ∀ U, run.value = some U → ∀ v, (U v).2 ≤ D) :
    (storeResult run).operations ≤
      run.operations + StoredShoreCost.materializationBudget n D + 1 := by
  cases hr : run.value with
  | none => simp only [storeResult, hr]; omega
  | some U =>
      have hm := StoredShoreCost.materialize_operations U D (hD U hr)
      simp only [storeResult, hr]
      omega

/-- The same branch solver with stored membership on every successful return. -/
def storedBranches {n : Nat} (solve : GlobalCost.MeasuredBranchSolver n) :
    GlobalCost.MeasuredBranchSolver n := fun j => storeResult (solve j)

theorem stored_branches_semantics {n : Nat} (solve : GlobalCost.MeasuredBranchSolver n) :
    GlobalCost.semanticBranches (storedBranches solve) = GlobalCost.semanticBranches solve := by
  funext j
  exact store_result_value (solve j)

theorem stored_branches_correct {n : Nat} (G : CompactInstance n)
    (solve : GlobalCost.MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (GlobalCost.semanticBranches solve)) :
    BranchSolverCorrect G (GlobalCost.semanticBranches (storedBranches solve)) := by
  rw [stored_branches_semantics]
  exact hs

theorem stored_branches_reads {n : Nat} (solve : GlobalCost.MeasuredBranchSolver n)
    (j : DensityBranch) (U : CountedShore n)
    (hU : (storedBranches solve j).value = some U) (v : Fin n) : (U v).2 ≤ 1 := by
  exact Nat.le_of_eq (store_result_reads (solve j) U hU v)

theorem stored_branches_operations {n : Nat} (solve : GlobalCost.MeasuredBranchSolver n)
    (B D : Nat) (hB : ∀ j, (solve j).operations ≤ B)
    (hD : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D)
    (j : DensityBranch) :
    (storedBranches solve j).operations ≤ B + StoredShoreCost.materializationBudget n D + 1 := by
  have hm := store_result_operations (solve j) D (hD j)
  change (storeResult (solve j)).operations ≤ _
  have hb := hB j
  omega

/-- The local endpoint step after the branch interface has returned. Storage
preparation is already in `storedBranches`; this bound concerns reconstruction. -/
theorem stored_branch_reconstruction_linear {n : Nat} (G : CompactInstance n)
    (ha : Active G) (solve : GlobalCost.MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (GlobalCost.semanticBranches solve)) (j : DensityBranch) :
    (GlobalCost.branchCandidate G ha (storedBranches solve)
      (stored_branches_correct G solve hs) j).operations ≤
      (storedBranches solve j).operations + (8*n + 45*G.support.length + 25) := by
  have h := GlobalCost.branch_candidate_operations G ha (storedBranches solve)
    (stored_branches_correct G solve hs) j 1 (stored_branches_reads solve j)
  simpa only [GlobalCost.reconstructionBudget, Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm] using h

def measuredBranches {n : Nat} (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) :
    GlobalCost.MeasuredBranchSolver n :=
  storedBranches (DensityRAM.measuredBranches G ha models)

theorem measured_branches_refine {n : Nat} (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) :
    GlobalCost.semanticBranches (measuredBranches G ha models) = executableBranchSolver G ha := by
  rw [measuredBranches, stored_branches_semantics, DensityRAM.measured_branches_refine]

theorem measured_branches_correct {n : Nat} (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) :
    BranchSolverCorrect G (GlobalCost.semanticBranches (measuredBranches G ha models)) := by
  rw [measured_branches_refine]
  exact executable_branch_solver_contract G ha

/-- The measured global facade, with one materialization per successful branch. -/
def fromModels {n : Nat} (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) : Counted (DensityResult G) :=
  GlobalCost.withDegrees G ha (measuredBranches G ha models)
    (measured_branches_correct G ha models)

theorem from_models_refines {n : Nat} (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) :
    (fromModels G ha models).value = executableDensitySolver G ha :=
  GlobalCost.with_degrees_refines_executable G ha (measuredBranches G ha models)
    (measured_branches_correct G ha models) (measured_branches_refine G ha models)

def compositionBudget {n : Nat} (G : CompactInstance n) (C D : Nat) : Nat :=
  4*(BranchRAM.solverBudget (strongBranchFuel G) C (OracleRAM.scalarBudget n G.support.length D) +
    StoredShoreCost.materializationBudget n D + 1) +
  4*GlobalCost.reconstructionBudget n G.support.length 1 + 60*n + 90*G.support.length + 160

theorem from_models_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) (C D : Nat)
    (hC : ∀ j, (models j).operationBound = C) (hD : ∀ j, (models j).readBound = D) :
    (fromModels G ha models).operations ≤ compositionBudget G C D := by
  apply GlobalCost.with_degrees_operations G ha (measuredBranches G ha models)
    (measured_branches_correct G ha models)
    (BranchRAM.solverBudget (strongBranchFuel G) C (OracleRAM.scalarBudget n G.support.length D) +
      StoredShoreCost.materializationBudget n D + 1) 1
  · apply stored_branches_operations
    · intro j
      simpa only [DensityRAM.measuredBranches, hC, hD] using BranchRAM.solve_operations G ha j (models j)
    · intro j U hU v
      have h := BranchRAM.solve_lookup_bound G ha j (models j) U hU v
      simpa only [hD] using h
  · exact stored_branches_reads (DensityRAM.measuredBranches G ha models)

def countedDensitySolver {n : Nat} (G : CompactInstance n) (ha : Active G) : Counted (DensityResult G) :=
  fromModels G ha (DensityRAM.concreteResidualModel G)

theorem counted_density_solver_refines {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).value = executableDensitySolver G ha :=
  from_models_refines G ha (DensityRAM.concreteResidualModel G)

theorem counted_density_solver_result_unchanged {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).value = (DensityRAM.countedDensitySolver G ha).value := by
  rw [counted_density_solver_refines, DensityRAM.counted_density_solver_refines]

theorem counted_density_solver_operations {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      compositionBudget G (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4)) :=
  from_models_operations G ha (DensityRAM.concreteResidualModel G)
    (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4))
    (fun _ => rfl) (fun _ => rfl)

theorem counted_density_solver_correct {n : Nat} (G : CompactInstance n) (ha : Active G) :
    DensityResultCorrect (countedDensitySolver G ha).value := by
  rw [counted_density_solver_refines]
  exact executable_density_solver_correct G ha

theorem counted_density_solver_value {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (densityResultFraction (countedDensitySolver G ha).value) = globalDensity G := by
  rw [counted_density_solver_refines]
  exact executable_density_solver_value G ha

theorem counted_density_solver_empty_iff {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityResultReportsEmpty (countedDensitySolver G ha).value = true ↔
      ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [counted_density_solver_refines]
  exact executable_density_solver_empty_iff G ha

theorem counted_density_solver_literal {n : Nat} (G : CompactInstance n) (ha : Active G) :
    LiteralDensityResult (countedDensitySolver G ha).value := by
  rw [counted_density_solver_refines]
  exact executable_density_solver_literal G ha

theorem counted_density_solver_output_bits {n : Nat} (G : CompactInstance n) (ha : Active G) :
    magnitudeBitLength (densityResultFraction (countedDensitySolver G ha).value).numerator ≤
      multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (densityResultFraction (countedDensitySolver G ha).value).denominator ≤
      multiplicityInputBits G.support+2 ∧
    densityResultPayloadBits (countedDensitySolver G ha).value ≤
      n+3*multiplicityInputBits G.support+4 := by
  rw [counted_density_solver_refines]
  exact executable_density_solver_output_bit_bounds G ha

end StoredDensityRAM
end Paper2
