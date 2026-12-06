import Paper2.FirstEndpointCost
import Paper2.FirstEndpointGlobal
import Paper2.StoredDensitySolverCost

/-!
The canonical measured facade with first-eligible L1 reconstruction.

On the nonempty global path, all four concrete branch optimizers are called once each.
Their successful shores are materialized by the existing charged adapter.
Only endpoint reconstruction changes: L1 decrements the first crossing support
record. Integer cross-product selection, initialization, H2 and degree caching
are reused. Exact refinement is to the corrected semantic facade; preservation
relative to the historical facade concerns literal fraction, shore and status,
not the deliberately corrected L1 count list.
-/

namespace Paper2
namespace FirstEndpointRAM

variable {n : Nat}
open UnitCost OracleRAM GlobalCost
open StoredDensityRAM (measuredBranches measured_branches_correct measured_branches_refine
  stored_branches_operations stored_branches_reads)

/-- One actual branch run, followed by the charged first-edge reconstruction. -/
def branchCandidate (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) (j : DensityBranch) :
    Counted (Option (DensityCandidate G)) :=
  let run := solve j
  match hr : run.value with
  | none => ⟨none, run.operations+1⟩
  | some U =>
      let hU := (hs.some_minimizes j (shoreValue U)
        (by simpa only [semanticBranches, Option.map_some] using congrArg (Option.map shoreValue) hr)).1
      let result := FirstEndpointCost.reconstruct G ha j U hU
      ⟨some result.value, run.operations+result.operations⟩

@[simp] theorem branch_candidate_value (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (j : DensityBranch) :
    (branchCandidate G ha solve hs j).value =
      FirstEndpointGlobal.solvedBranchCandidate G ha (semanticBranches solve) hs j := by
  unfold branchCandidate
  dsimp only
  split
  · rename_i hr
    unfold FirstEndpointGlobal.solvedBranchCandidate
    split
    · rfl
    · rename_i V hv
      simp [semanticBranches, hr] at hv
  · rename_i U hr
    unfold FirstEndpointGlobal.solvedBranchCandidate
    split
    · rename_i hv
      simp [semanticBranches, hr] at hv
    · rename_i V hv
      have he : shoreValue U = V := by simpa [semanticBranches, hr] using hv
      subst V
      simp only [FirstEndpointCost.reconstruct_value]

theorem branch_candidate_operations (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (j : DensityBranch) (D : Nat)
    (hquery : ∀ U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (branchCandidate G ha solve hs j).operations ≤
      (solve j).operations + reconstructionBudget n G.support.length D := by
  unfold branchCandidate
  dsimp only
  split
  · simp only [reconstructionBudget]
    omega
  · rename_i U hr
    have hU := (hs.some_minimizes j (shoreValue U)
      (by simpa only [semanticBranches, Option.map_some] using congrArg (Option.map shoreValue) hr)).1
    have hc := FirstEndpointCost.reconstruct_operations G ha j U hU D (hquery U hr)
    exact Nat.add_le_add_left hc _

/-- This bound includes the successful branch-arm charge and the absence case. -/
theorem stored_branch_reconstruction_linear (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (j : DensityBranch) :
    (branchCandidate G ha (StoredDensityRAM.storedBranches solve)
      (StoredDensityRAM.stored_branches_correct G solve hs) j).operations ≤
      (StoredDensityRAM.storedBranches solve j).operations + (8*n+45*G.support.length+25) := by
  have h := branch_candidate_operations G ha (StoredDensityRAM.storedBranches solve)
    (StoredDensityRAM.stored_branches_correct G solve hs) j 1 (stored_branches_reads solve j)
  simpa only [reconstructionBudget, Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm] using h

theorem branch_candidate_low1_first_eligible (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (c : DensityCandidate G) (hc : (branchCandidate G ha solve hs .low1).value = some c) :
    ∃ before e after, G.support = before ++ e :: after ∧
      (∀ d ∈ before, edgeCrosses c.shore d = false) ∧ edgeCrosses c.shore e = true ∧
      c.counts = ((e.multiplicity : Int)-1) :: graphIntegerCapacities after c.shore := by
  rw [branch_candidate_value] at hc
  exact FirstEndpointGlobal.solved_low1_first_eligible G ha (semanticBranches solve) hs c hc

def branchCandidates (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    List DensityBranch → Counted (List (DensityCandidate G))
  | [] => ⟨[], 1⟩
  | j :: js =>
      let current := branchCandidate G ha solve hs j
      let rest := branchCandidates G ha solve hs js
      ⟨match current.value with | none => rest.value | some c => c :: rest.value,
       current.operations+rest.operations+3⟩

@[simp] theorem branch_candidates_value (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (js : List DensityBranch) :
    (branchCandidates G ha solve hs js).value =
      js.filterMap (FirstEndpointGlobal.solvedBranchCandidate G ha (semanticBranches solve) hs) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [branchCandidates, branch_candidate_value, ih, List.filterMap_cons]
    cases FirstEndpointGlobal.solvedBranchCandidate G ha (semanticBranches solve) hs j <;> rfl

theorem branch_candidates_operations (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (js : List DensityBranch) (B D : Nat)
    (hsolve : ∀ j, (solve j).operations ≤ B)
    (hquery : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (branchCandidates G ha solve hs js).operations ≤
      js.length*(B+reconstructionBudget n G.support.length D+3)+1 := by
  induction js with
  | nil => simp [branchCandidates]
  | cons j js ih =>
    have hc := branch_candidate_operations G ha solve hs j D (hquery j)
    have hb := hsolve j
    simp only [branchCandidates, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega


def completions (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) : Counted (List (DensityCandidate G)) :=
  let branches := branchCandidates G ha solve hs densityBranches
  let h2 := h2Candidate G degrees hd
  ⟨branches.value ++ h2.value.toList,
   branches.operations+h2.operations+2*branches.value.length+3⟩

@[simp] theorem completions_value (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    (completions G ha degrees hd solve hs).value =
      FirstEndpointGlobal.completedCandidates G ha degrees hd (semanticBranches solve) hs := by
  simp [completions, FirstEndpointGlobal.completedCandidates, FirstEndpointGlobal.solvedBranchCandidates]

theorem completions_length (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    (completions G ha degrees hd solve hs).value.length ≤ 5 := by
  rw [completions_value]
  exact FirstEndpointGlobal.completed_candidates_length G ha degrees hd (semanticBranches solve) hs

theorem completions_operations (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) (B D : Nat)
    (hsolve : ∀ j, (solve j).operations ≤ B)
    (hquery : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (completions G ha degrees hd solve hs).operations ≤
      4*B+4*reconstructionBudget n G.support.length D+15*n+35*G.support.length+60 := by
  have hb := branch_candidates_operations G ha solve hs densityBranches B D hsolve hquery
  have hh := h2_candidate_operations G degrees hd
  have hl : (branchCandidates G ha solve hs densityBranches).value.length ≤ 4 := by
    rw [branch_candidates_value]
    exact List.length_filterMap_le _ densityBranches
  have hfour : densityBranches.length = 4 := rfl
  rw [hfour] at hb
  dsimp only [completions]
  simp only [Nat.mul_add] at hb
  omega

/-- Measured global solver: one unit witness, four branch optimizers and H2 only
in the nonempty case, and the actual integer cross-product maximum. -/
def global (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) : Counted (DensityResult G) :=
  let initial := UnitCost.witness G degrees
  match hi : initial.value with
  | none => ⟨.empty, initial.operations+1⟩
  | some p =>
      let hy := (UnitCost.witness_correct G ha degrees hd p.1 p.2 hi).1
      let base := candidate G (simpleQuery p.1) p.2 hy
      let cs := completions G ha degrees hd solve hs
      let chosen := select base.value cs.value
      ⟨chosen.value.result, initial.operations+base.operations+cs.operations+chosen.operations+3⟩

@[simp] theorem global_value (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    (global G ha degrees hd solve hs).value = FirstEndpointGlobal.globalDensitySolver G ha degrees hd (semanticBranches solve) hs := by
  unfold global
  dsimp only
  split
  · rename_i hi
    have hn : initialUnitWitnessFromDegrees G degrees = none := by
      rw [← UnitCost.witness_value]; exact hi
    unfold FirstEndpointGlobal.globalDensitySolver
    split
    · rfl
    · rename_i p hp
      rw [hn] at hp
      contradiction
  · rename_i p hi
    have hp : initialUnitWitnessFromDegrees G degrees = some p := by
      rw [← UnitCost.witness_value]; exact hi
    unfold FirstEndpointGlobal.globalDensitySolver
    split
    · rename_i hn
      rw [hp] at hn
      contradiction
    · rename_i q hq
      have he : p = q := Option.some.inj (hp.symm.trans hq)
      subst q
      simp only [select_value, completions_value, FirstEndpointGlobal.finishFromInitial]
      exact congrArg (fun base => (selectCandidates base
        (FirstEndpointGlobal.completedCandidates G ha degrees hd (semanticBranches solve) hs)).result)
        (candidate_value G (simpleQuery p.1) p.2
          (UnitCost.witness_correct G ha degrees hd p.1 p.2 hi).1)

theorem global_operations (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) (B D : Nat)
    (hsolve : ∀ j, (solve j).operations ≤ B)
    (hquery : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (global G ha degrees hd solve hs).operations ≤
      4*B+4*reconstructionBudget n G.support.length D+50*n+70*G.support.length+150 := by
  have hw := UnitCost.witness_operations_le G degrees
  unfold global
  dsimp only
  split
  · dsimp only; omega
  · rename_i p hi
    have hf := candidate_operations G (simpleQuery p.1) p.2
      (UnitCost.witness_correct G ha degrees hd p.1 p.2 hi).1 1 (fun _ => Nat.le_refl 1)
    have hc := completions_operations G ha degrees hd solve hs B D hsolve hquery
    have hl := completions_length G ha degrees hd solve hs
    dsimp only
    rw [select_operations]
    simp only [Nat.mul_add, Nat.mul_one] at hf
    omega

/-- The degree vector is built once, then both vertex scans share indexed reads. -/
def withDegrees (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) : Counted (DensityResult G) :=
  let table := DegreeCost.build G
  let degrees := degreeRead table.value
  let hd : ∀ v, degrees v = vertexDegree G.support v := by
    intro v
    simp [degrees, table, degree_vector_correct]
  let result := global G ha degrees hd solve hs
  ⟨result.value, table.operations+result.operations⟩

@[simp] theorem with_degrees_value (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    (withDegrees G ha solve hs).value =
      FirstEndpointGlobal.globalDensitySolver G ha (degreeRead (degreeVector G)) (degree_vector_correct G) (semanticBranches solve) hs := by
  simp only [withDegrees, DegreeCost.build_value, global_value]

theorem with_degrees_operations (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) (B D : Nat)
    (hsolve : ∀ j, (solve j).operations ≤ B)
    (hquery : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (withDegrees G ha solve hs).operations ≤
      4*B+4*reconstructionBudget n G.support.length D+60*n+90*G.support.length+160 := by
  have hg := global_operations G ha (degreeRead (DegreeCost.build G).value)
    (by simp [degree_vector_correct]) solve hs B D hsolve hquery
  have hd := DegreeCost.build_operations G
  unfold withDegrees
  dsimp only
  omega


/-- This equality is the final specialization hook: a measured implementation of
all four concrete branches refines the public concrete solver, including its
stored numerator, denominator, empty flag and compact witness. -/
theorem with_degrees_refines_executable (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (hrefines : semanticBranches solve = executableBranchSolver G ha) :
    (withDegrees G ha solve hs).value = FirstEndpointGlobal.executableDensitySolver G ha := by
  rw [with_degrees_value]
  simp only [hrefines, FirstEndpointGlobal.executableDensitySolver]

/-- Correctness of the counted global assembly is inherited by exact functional
refinement, independently of any numerical cost bounds. -/
theorem with_degrees_correct (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve)) :
    DensityResultCorrect (withDegrees G ha solve hs).value := by
  rw [with_degrees_value]
  exact FirstEndpointGlobal.global_density_solver_correct G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (semanticBranches solve) hs

/-- The measured global facade, with one materialization per successful branch. -/
def fromModels {n : Nat} (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) : Counted (DensityResult G) :=
  withDegrees G ha (measuredBranches G ha models)
    (measured_branches_correct G ha models)

theorem from_models_refines {n : Nat} (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) :
    (fromModels G ha models).value = FirstEndpointGlobal.executableDensitySolver G ha :=
  with_degrees_refines_executable G ha (measuredBranches G ha models)
    (measured_branches_correct G ha models) (measured_branches_refine G ha models)

abbrev compositionBudget {n : Nat} (G : CompactInstance n) (C D : Nat) : Nat :=
  StoredDensityRAM.compositionBudget G C D

theorem from_models_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) (C D : Nat)
    (hC : ∀ j, (models j).operationBound = C) (hD : ∀ j, (models j).readBound = D) :
    (fromModels G ha models).operations ≤ compositionBudget G C D := by
  apply with_degrees_operations G ha (measuredBranches G ha models)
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
    (countedDensitySolver G ha).value = FirstEndpointGlobal.executableDensitySolver G ha :=
  from_models_refines G ha (DensityRAM.concreteResidualModel G)

/-- The corrected count list is intentionally not equated with the historical
one. The literal integer fraction, emptiness and selected shore are preserved. -/
theorem counted_density_solver_preserves {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityResultFraction (countedDensitySolver G ha).value =
      densityResultFraction (StoredDensityRAM.countedDensitySolver G ha).value ∧
    densityResultReportsEmpty (countedDensitySolver G ha).value =
      densityResultReportsEmpty (StoredDensityRAM.countedDensitySolver G ha).value ∧
    (densityResultWitness (countedDensitySolver G ha).value).map Prod.fst =
      (densityResultWitness (StoredDensityRAM.countedDensitySolver G ha).value).map Prod.fst := by
  rw [counted_density_solver_refines, StoredDensityRAM.counted_density_solver_refines]
  exact FirstEndpointGlobal.executable_density_solver_preserves G ha

theorem counted_density_solver_operations {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      compositionBudget G (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4)) :=
  from_models_operations G ha (DensityRAM.concreteResidualModel G)
    (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4))
    (fun _ => rfl) (fun _ => rfl)

theorem counted_density_solver_correct {n : Nat} (G : CompactInstance n) (ha : Active G) :
    DensityResultCorrect (countedDensitySolver G ha).value := by
  rw [counted_density_solver_refines]
  exact FirstEndpointGlobal.executable_density_solver_correct G ha

theorem counted_density_solver_value {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (densityResultFraction (countedDensitySolver G ha).value) = globalDensity G := by
  rw [counted_density_solver_refines]
  exact FirstEndpointGlobal.executable_density_solver_value G ha

theorem counted_density_solver_empty_iff {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityResultReportsEmpty (countedDensitySolver G ha).value = true ↔
      ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [counted_density_solver_refines]
  exact FirstEndpointGlobal.executable_density_solver_empty_iff G ha

theorem counted_density_solver_literal {n : Nat} (G : CompactInstance n) (ha : Active G) :
    LiteralDensityResult (countedDensitySolver G ha).value := by
  rw [counted_density_solver_refines]
  exact FirstEndpointGlobal.executable_density_solver_literal G ha

theorem counted_density_solver_output_bits {n : Nat} (G : CompactInstance n) (ha : Active G) :
    magnitudeBitLength (densityResultFraction (countedDensitySolver G ha).value).numerator ≤
      multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (densityResultFraction (countedDensitySolver G ha).value).denominator ≤
      multiplicityInputBits G.support+2 ∧
    densityResultPayloadBits (countedDensitySolver G ha).value ≤
      n+3*multiplicityInputBits G.support+4 := by
  rw [counted_density_solver_refines]
  exact FirstEndpointGlobal.executable_density_solver_output_bits G ha

end FirstEndpointRAM
end Paper2
