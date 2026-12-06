import Paper2.GlobalSolverCost
import Paper2.StrongBranchRAM
import Paper2.OracleBranchCost

/-!
Final RAM composition. The generic model adapter in this section preserves the
actual measured shore predicates through the accelerated integer branch loop
and into compact-witness reconstruction. The concrete residual-model instance
below discharges all implementation and cost premises.
-/

namespace Paper2
namespace DensityRAM

/-- Preserve both the measured returned shore and the charged branch execution. -/
def measuredBranches (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) : GlobalCost.MeasuredBranchSolver n :=
  fun j =>
    let answer := BranchRAM.solve G ha j (models j)
    ⟨answer.1, answer.2⟩

theorem measured_branches_refine (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) :
    GlobalCost.semanticBranches (measuredBranches G ha models) = executableBranchSolver G ha := by
  funext j
  exact BranchRAM.solve_refines G ha j (models j)

theorem measured_branches_correct (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) :
    BranchSolverCorrect G (GlobalCost.semanticBranches (measuredBranches G ha models)) := by
  rw [measured_branches_refine]
  exact executable_branch_solver_contract G ha

/-- Fully assembled counted algorithm for a family of explicit residual models. -/
def fromModels (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) : UnitCost.Counted (DensityResult G) :=
  GlobalCost.withDegrees G ha (measuredBranches G ha models) (measured_branches_correct G ha models)

theorem from_models_refines (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) :
    (fromModels G ha models).value = executableDensitySolver G ha :=
  GlobalCost.with_degrees_refines_executable G ha (measuredBranches G ha models)
    (measured_branches_correct G ha models) (measured_branches_refine G ha models)


def compositionBudget (G : CompactInstance n) (C D : Nat) : Nat :=
  4*BranchRAM.solverBudget (strongBranchFuel G) C (OracleRAM.scalarBudget n G.support.length D) +
  4*GlobalCost.reconstructionBudget n G.support.length D + 60*n+90*G.support.length+160

/-- Count composition from a family of residual models with common concrete
bounds. The final instance below fixes these constants as support polynomials. -/
theorem from_models_operations (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) (C D : Nat)
    (hC : ∀ j, (models j).operationBound = C) (hD : ∀ j, (models j).readBound = D) :
    (fromModels G ha models).operations ≤ compositionBudget G C D := by
  apply GlobalCost.with_degrees_operations G ha (measuredBranches G ha models)
    (measured_branches_correct G ha models)
    (BranchRAM.solverBudget (strongBranchFuel G) C (OracleRAM.scalarBudget n G.support.length D)) D
  · intro j
    simpa only [measuredBranches, hC, hD] using BranchRAM.solve_operations G ha j (models j)
  · intro j U hU v
    have h := BranchRAM.solve_lookup_bound G ha j (models j) U hU v
    simpa only [hD] using h


/-- The exact iteration fuel depends only on vertex and support-record counts. -/
def supportFuel (n m : Nat) : Nat :=
  2*(n+m+2)*((9*(n+m+1)).log2+1)+1

theorem support_fuel_eq (G : CompactInstance n) :
    strongBranchFuel G = supportFuel n G.support.length := by
  rw [strong_branch_fuel_formula]
  simp only [incidenceDimension, supportFuel]

/-- A plain polynomial bound is also available, without leaving a logarithm
inside the final RAM upper bound. -/
theorem support_fuel_polynomial (n m : Nat) :
    supportFuel n m ≤ 20*(n+m+2)^2 := by
  have hl := Nat.log2_le_self (9*(n+m+1))
  have hs : (9*(n+m+1)).log2+1 ≤ 9*(n+m+2) := by omega
  have hm := Nat.mul_le_mul_left (2*(n+m+2)) hs
  have he : 2*(n+m+2)*(9*(n+m+2)) = 18*(n+m+2)^2 := by
    simp only [Nat.pow_two]
    calc
      2*(n+m+2)*(9*(n+m+2)) = (2*9)*((n+m+2)*(n+m+2)) := by ac_rfl
      _ = 18*((n+m+2)*(n+m+2)) := rfl
  rw [he] at hm
  have hp : 1 ≤ (n+m+2)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos (by omega) (by omega)
  unfold supportFuel
  omega


def polynomialCompositionBudget (n m C D : Nat) : Nat :=
  4*BranchRAM.solverBudget (20*(n+m+2)^2) C (OracleRAM.scalarBudget n m D) +
  4*GlobalCost.reconstructionBudget n m D + 60*n+90*m+160

theorem composition_budget_polynomial (G : CompactInstance n) (C D : Nat) :
    compositionBudget G C D ≤ polynomialCompositionBudget n G.support.length C D := by
  have hf := support_fuel_polynomial n G.support.length
  rw [← support_fuel_eq G] at hf
  have hm : BranchRAM.solverBudget (strongBranchFuel G) C
      (OracleRAM.scalarBudget n G.support.length D) ≤
      BranchRAM.solverBudget (20*(n+G.support.length+2)^2) C
        (OracleRAM.scalarBudget n G.support.length D) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hf 2)
  unfold compositionBudget polynomialCompositionBudget
  omega

theorem from_models_polynomial_operations (G : CompactInstance n) (ha : Active G)
    (models : (j : DensityBranch) → BranchRAM.ResidualModel G j) (C D : Nat)
    (hC : ∀ j, (models j).operationBound = C) (hD : ∀ j, (models j).readBound = D) :
    (fromModels G ha models).operations ≤ polynomialCompositionBudget n G.support.length C D :=
  Nat.le_trans (from_models_operations G ha models C D hC hD) (composition_budget_polynomial G C D)


/-- The residual model is completely concrete: descriptor enumeration, parity
cuts, FIFO shortest augmentations and shore recovery are all instantiated. -/
def concreteResidualModel (G : CompactInstance n) (j : DensityBranch) : BranchRAM.ResidualModel G j where
  solve := fun p => OracleRAM.branchResidualCounted G j p.numerator p.denominator
  operationBound := OracleRAM.residualOracleBudget n G.support.length
  readBound := 100*(n+4)
  refines := fun p => OracleRAM.branch_residual_counted_value G j p.numerator p.denominator
  operations_le := fun p => OracleRAM.branch_residual_counted_charge G j p.numerator p.denominator
  reads_le := fun p U hU => OracleRAM.branch_residual_counted_lookup G j p.numerator p.denominator U hU

/-- The concrete measured algorithm, with no residual or branch-solver premise. -/
def countedDensitySolver (G : CompactInstance n) (ha : Active G) : UnitCost.Counted (DensityResult G) :=
  fromModels G ha (concreteResidualModel G)

/-- Exact result identity, including integer storage and the chosen compact witness. -/
theorem counted_density_solver_refines (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).value = executableDensitySolver G ha :=
  from_models_refines G ha (concreteResidualModel G)

/-- A literal arithmetic polynomial in n and m. All oracle construction,
ordinary-flow, fractional-loop and global reconstruction bounds are substituted;
there is no magnitude, input-bit-length or abstract oracle-cost argument. -/
def densityOperationBudget (n m : Nat) : Nat :=
  polynomialCompositionBudget n m (OracleRAM.residualOracleBudget n m) (100*(n+4))

/-- Complete concrete arithmetic/comparison RAM bound, independent of the
binary magnitudes of all multiplicities and capacities. -/
theorem counted_density_solver_operations (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤ densityOperationBudget n G.support.length :=
  from_models_polynomial_operations G ha (concreteResidualModel G)
    (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4))
    (fun _ => rfl) (fun _ => rfl)

/-- The unrelaxed bound retains the exact support logarithm in the iteration fuel. -/
theorem counted_density_solver_logarithmic_operations (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      compositionBudget G (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4)) :=
  from_models_operations G ha (concreteResidualModel G)
    (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4))
    (fun _ => rfl) (fun _ => rfl)

theorem counted_density_solver_correct (G : CompactInstance n) (ha : Active G) :
    DensityResultCorrect (countedDensitySolver G ha).value := by
  rw [counted_density_solver_refines]
  exact executable_density_solver_correct G ha

theorem counted_density_solver_value (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (densityResultFraction (countedDensitySolver G ha).value) = globalDensity G := by
  rw [counted_density_solver_refines]
  exact executable_density_solver_value G ha

theorem counted_density_solver_empty_iff (G : CompactInstance n) (ha : Active G) :
    densityResultReportsEmpty (countedDensitySolver G ha).value = true ↔
      ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [counted_density_solver_refines]
  exact executable_density_solver_empty_iff G ha

/-- A concrete combined certificate: exact implemented result, mathematical
correctness, and a support-polynomial primitive operation count. Intermediate
integer bit bounds and output-storage bounds are supplied by their modules. -/
theorem counted_density_solver_certificate (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).value = executableDensitySolver G ha ∧
    DensityResultCorrect (countedDensitySolver G ha).value ∧
    (countedDensitySolver G ha).operations ≤ densityOperationBudget n G.support.length :=
  ⟨counted_density_solver_refines G ha, counted_density_solver_correct G ha,
   counted_density_solver_operations G ha⟩

end DensityRAM
end Paper2
