import Paper2.GlobalSolver
import Paper2.DegreeCache
import Paper2.StrongBranchSolver

/-!
The final concrete compact-density solver. All branch, residual, parity-cut,
and flow contracts are discharged by the implemented solver stack. Its degree
vector is constructed once and then captured by indexed lookup. The public
function takes only a compact instance and the manuscript's active hypothesis.
-/

namespace Paper2

/-- The support-fuel integer branch loop implements the exact branch contract. -/
theorem executable_branch_solver_contract {n : Nat} (G : CompactInstance n) (ha : Active G) :
    BranchSolverCorrect G (executableBranchSolver G ha) :=
  ⟨executable_branch_solver_none_iff G ha, executable_branch_solver_correct G ha⟩

/-- Complete concrete solver with a single degree-cache construction. Integer
cross products choose a maximizer; the output fraction is not gcd-normalized. -/
def executableDensitySolver {n : Nat} (G : CompactInstance n) (ha : Active G) : DensityResult G :=
  let table := degreeVector G
  globalDensitySolver G ha (degreeRead table) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

/-- No external oracle or branch-optimality premise remains in this theorem. -/
theorem executable_density_solver_correct {n : Nat} (G : CompactInstance n) (ha : Active G) :
    DensityResultCorrect (executableDensitySolver G ha) :=
  global_density_solver_correct G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

/-- Exact standalone density, in both the empty and nonempty cases. -/
theorem executable_density_solver_value {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (densityResultFraction (executableDensitySolver G ha)) = globalDensity G :=
  global_density_solver_value G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

/-- The algorithm's empty flag is equivalent to mathematical family emptiness. -/
theorem executable_density_solver_empty_iff {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityResultReportsEmpty (executableDensitySolver G ha) = true ↔
      ¬ ∃ U ys, CompactAdmissible G U ys :=
  global_density_solver_empty_iff G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

/-- Empty families return exactly (0,1), the true empty flag, and no witness. -/
theorem executable_density_solver_empty_output {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hempty : ¬ ∃ U ys, CompactAdmissible G U ys) :
    (densityResultFraction (executableDensitySolver G ha)).numerator = 0 ∧
    (densityResultFraction (executableDensitySolver G ha)).denominator = 1 ∧
    densityResultReportsEmpty (executableDensitySolver G ha) = true ∧
    densityResultWitness (executableDensitySolver G ha) = none :=
  global_density_solver_empty_output G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha) hempty

/-- For every nonempty admissible family, the computed compact witness attains
its global density. No expanded-copy witness must be built to run the solver. -/
theorem executable_density_solver_attains {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U ys, densityResultWitness (executableDensitySolver G ha) = some (U, ys) ∧
      CompactAdmissible G U ys ∧ compactPairDensity G U ys = globalDensity G :=
  global_density_solver_attains G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha) hne

/-- The stored integer denominator is always positive; lowest terms are not a
requirement of the manuscript's exact-rational output contract. -/
theorem executable_density_solver_fraction_valid {n : Nat} (G : CompactInstance n) (ha : Active G) :
    0 ≤ (densityResultFraction (executableDensitySolver G ha)).numerator ∧
    0 < (densityResultFraction (executableDensitySolver G ha)).denominator :=
  ⟨(densityResultFraction (executableDensitySolver G ha)).numerator_nonneg,
   (densityResultFraction (executableDensitySolver G ha)).denominator_pos⟩

end Paper2
