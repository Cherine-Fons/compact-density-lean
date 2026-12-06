import Paper2.AcceleratedBranchOutput
import Paper2.ReplayBranchCost
import Paper2.StandardBranchCertificate

/-! The measured Algorithm 2 (accelerated) uses the full Algorithm 1 (residual)
control path on each query, including eligibility checks and cut-score recovery. -/
namespace Paper2.AtomicReplay
open OracleRAM

private def query {n : Nat} (G : CompactInstance n) (j : DensityBranch) (p : StoredParameter) :
    Option (CountedShore n) × Nat :=
  let run := branchResultCounted G j p.numerator p.denominator
  (run.1.map Prod.fst,run.2+3)

private theorem query_refines {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (p : StoredParameter) :
    (query G j p).1.map shoreValue = executableBranchResidual G j p.numerator p.denominator := by
  have h := branch_result_counted_value G j p.numerator p.denominator
  rw [branch_result_eq_counted,branch_residual_counted_value] at h
  have he := congrArg (Option.map Prod.fst) h
  cases hq : executableBranchResidual G j p.numerator p.denominator <;>
    simpa only [query,Option.map_map,Function.comp_def,hq,Option.map_none,Option.map_some] using he

/-- The scored residual oracle is invoked exactly once per query. Discarding
its stored score and exposing the counted shore costs three additional units. -/
def residualModel {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    BranchRAM.ResidualModel G j where
  solve := query G j
  operationBound := 288000000*max 1 (branchAtoms G j).length*(n+3)^3*(G.support.length+n)^2+3
  readBound := 100*(n+4)
  refines := query_refines G j
  operations_le := fun p => Nat.add_le_add_right (branch_result_counted_operations G j
    p.numerator p.denominator) 3
  reads_le := by
    intro p U h
    obtain ⟨⟨W,k⟩,hk,rfl⟩ := Option.map_eq_some_iff.mp h
    exact branch_result_counted_lookup G j p.numerator p.denominator W k hk

def acceleratedSolve {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    Option (StoredParameter × CountedShore n) × Nat :=
  BranchRAM.solveWithOutput G ha j (residualModel G j)

theorem accelerated_solve_none_iff {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) :
    (acceleratedSolve G ha j).1 = none ↔ ¬ ∃ U, BranchDomain G j U :=
  BranchRAM.solve_with_output_none_iff G ha j (residualModel G j)

theorem accelerated_solve_certificate {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (p : StoredParameter) (U : CountedShore n)
    (h : (acceleratedSolve G ha j).1 = some (p,U)) :
    BranchDomain G j (shoreValue U) ∧ p.value = branchRatio G j (shoreValue U) ∧
      (∀ W, BranchDomain G j W → p.value ≤ branchRatio G j W) ∧ 0 < p.denominator ∧
      signedBitLength p.numerator ≤ strongBranchIntegerBits G ∧
      magnitudeBitLength (p.denominator : Int) ≤ strongBranchIntegerBits G :=
  BranchRAM.solve_with_output_certificate G ha j (residualModel G j) p U h

/-- Charges refer to the literal guarded residual oracle and the accelerated
integer-pair driver. The factor R may be any positive bound on the number of
listed descriptors for this branch. -/
theorem accelerated_solve_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (R : Nat) (hR : 1 ≤ R) (hc : (branchAtoms G j).length ≤ R) :
    (acceleratedSolve G ha j).2 ≤ 27000000000*incidenceDimension G*(incidenceDimension G).log2*
      R*(n+3)^3*(G.support.length+n)^2 := by
  let m := G.support.length
  let M := incidenceDimension G
  let fac := R*(n+3)^3*(m+n)^2
  let modl := residualModel G j
  have hd := DensityRAM.compact_support_dimension_lower_bounds G
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hlog : 1 ≤ M.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hprod : 1 ≤ M*M.log2 := Nat.mul_pos (by omega) hlog
  have hl := DensityRAM.support_logarithmic_factor_bound M hM
  have hf : strongBranchFuel G+2 ≤ 27*(M*M.log2) := by
    rw [strong_branch_fuel_formula]
    change 2*(M+1)*((9*M).log2+1)+1+2 ≤ _
    simp only [Nat.mul_assoc] at hl ⊢
    omega
  have hmax := Nat.max_le.mpr ⟨hR,hc⟩
  have hmg : max 1 (branchAtoms G j).length*(n+3)^3*(m+n)^2 ≤ fac :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmax)
  have hfac : 1 ≤ fac := Nat.mul_pos (Nat.mul_pos hR (Nat.pow_pos (by omega)))
    (Nat.pow_pos (by dsimp [m]; omega))
  have hm : modl.operationBound ≤ 288000000*fac+3 := by
    have hx := Nat.mul_le_mul_left 288000000 hmg
    change 288000000*max 1 (branchAtoms G j).length*(n+3)^3*(m+n)^2+3 ≤ _
    simpa only [Nat.mul_assoc] using Nat.add_le_add_right hx 3
  have hs : 14400000*fac+5*scalarBudget n m (100*(n+4))+80 ≤ 100000000*fac := by
    simpa only [fac,Nat.mul_assoc] using
      StandardRAM.branch_round_manuscript_bound n m R hd.1 hd.2.1 hR
  have hr : 2*modl.operationBound+7*scalarBudget n m (100*(n+4))+160 ≤
      1000000000*fac := by omega
  have bound := BranchRAM.solve_with_output_operations G ha j modl
  have hboth := Nat.mul_le_mul hf hr
  change (acceleratedSolve G ha j).2 ≤ (strongBranchFuel G+2)*
    (2*modl.operationBound+7*scalarBudget n m (100*(n+4))+160) at bound
  have hh := Nat.le_trans bound hboth
  calc
    _ ≤ 27*(M*M.log2)*(1000000000*fac) := hh
    _ = _ := by dsimp only [fac,M,m]; grind

end Paper2.AtomicReplay
