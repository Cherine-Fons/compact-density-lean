import Paper2.StandardStoredLoop
import Paper2.StrongBranchRAM

/-!
Counted execution of Appendix A's standard-only loop. Each loop round makes
one residual query. The erased result preserves the literal stored pair and
chosen shore of the ordinary integer implementation. The model is instantiated
with the existing parity/flow implementation in StandardBranchCertificate.
-/
namespace Paper2
namespace StandardRAM

open BranchRAM

def loop {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U) :
    Nat → StoredParameter →
      Option (StoredParameter × Point G j model.readBound) × Nat
  | 0, _ => (none, 1)
  | fuel+1, p =>
    let x := certifiedOracle G ha j model hne p
    let residual := OracleRAM.residualCounted G j p.numerator p.denominator x.1.shore
    if residual.1 = 0 then (some (p,x.1), x.2+residual.2+4)
    else
      let q := standardBranchParameter G ha j x.1.erase.val x.1.feasible
      let resetCost := 2*(OracleRAM.branchScalarsCounted G j x.1.shore).2+4
      let rest := loop G ha j model hne fuel q
      (rest.1, x.2+residual.2+resetCost+rest.2+5)

theorem loop_refines {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) :
    eraseOutput (loop G ha j model hne fuel p).1 =
      standardStoredLoop executableCutEngine G ha j hne fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    let x := certifiedOracle G ha j model hne p
    have hx := certified_oracle_refines G ha j model hne p
    have hv : OracleRAM.shoreValue x.1.shore =
        (certifiedBranchOracle executableCutEngine G ha j hne p).val :=
      congrArg Subtype.val hx
    simp only [loop, OracleRAM.residual_counted_value, standardStoredLoop]
    rw [hv]
    by_cases hz : clearedResidual G j p.numerator p.denominator
        (certifiedBranchOracle executableCutEngine G ha j hne p).val = 0
    · simp only [hz,ite_true,eraseOutput,Option.map_some]
      exact congrArg (fun y => some (p,y)) hx
    · simp only [hz,ite_false]
      have hq : standardBranchParameter G ha j x.1.erase.val x.1.feasible =
          standardBranchParameter G ha j
            (certifiedBranchOracle executableCutEngine G ha j hne p).val
            (certifiedBranchOracle executableCutEngine G ha j hne p).property := by
        rw [← hx]
      rw [← hq]
      exact ih _

def roundBudget (C S : Nat) : Nat := C+3*S+24

theorem loop_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) :
    (loop G ha j model hne fuel p).2 ≤
      (fuel+1)*roundBudget model.operationBound
        (OracleRAM.scalarBudget n G.support.length model.readBound) := by
  induction fuel generalizing p with
  | zero => simp only [loop,Nat.zero_add,Nat.one_mul,roundBudget]; omega
  | succ fuel ih =>
    let x := certifiedOracle G ha j model hne p
    have hx := certified_oracle_operations G ha j model hne p
    have hr := OracleRAM.residual_counted_bound G j p.numerator p.denominator
      x.1.shore model.readBound x.1.bounded
    have hs := OracleRAM.branch_scalars_counted_bound G j x.1.shore
      model.readBound x.1.bounded
    have ht := ih (standardBranchParameter G ha j x.1.erase.val x.1.feasible)
    have hstop : x.2+(OracleRAM.residualCounted G j p.numerator p.denominator x.1.shore).2+4 ≤
        roundBudget model.operationBound
          (OracleRAM.scalarBudget n G.support.length model.readBound) := by
      unfold roundBudget
      change x.2 ≤ model.operationBound at hx
      omega
    have hround : x.2+(OracleRAM.residualCounted G j p.numerator p.denominator x.1.shore).2+
        (2*(OracleRAM.branchScalarsCounted G j x.1.shore).2+4)+5 ≤
        roundBudget model.operationBound
          (OracleRAM.scalarBudget n G.support.length model.readBound) := by
      unfold roundBudget
      change x.2 ≤ model.operationBound at hx
      omega
    have hm := Nat.mul_le_mul_right
      (roundBudget model.operationBound (OracleRAM.scalarBudget n G.support.length model.readBound))
      (show 1 ≤ fuel+1+1 by omega)
    simp only [Nat.one_mul] at hm
    simp only [loop]
    split
    · exact Nat.le_trans hstop hm
    · rw [Nat.add_mul,Nat.one_mul]
      change x.2+(OracleRAM.residualCounted G j p.numerator p.denominator x.1.shore).2+
        (2*(OracleRAM.branchScalarsCounted G j x.1.shore).2+4)+
        (loop G ha j model hne fuel
          (standardBranchParameter G ha j x.1.erase.val x.1.feasible)).2+5 ≤ _
      omega

def eraseResult {n : Nat} (out : Option (StoredParameter × OracleRAM.CountedShore n)) :
    Option (StoredParameter × Shore n) :=
  out.map (fun answer => (answer.1, OracleRAM.shoreValue answer.2))

def solveWithFuel {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (fuel : Nat) :
    Option (StoredParameter × OracleRAM.CountedShore n) × Nat :=
  let first := model.solve zeroStoredParameter
  match hs : first.1 with
  | none => (none, first.2+3)
  | some U =>
    let x₀ := pointOfResult G ha j model zeroStoredParameter U hs
    let hne : ∃ W, BranchDomain G j W := ⟨x₀.erase.val,x₀.feasible⟩
    let p := initialStandardParameter G ha j x₀.erase.val x₀.feasible
    let out := loop G ha j model hne fuel p
    (out.1.map (fun answer => (answer.1,answer.2.shore)), first.2+
      3*(OracleRAM.branchScalarsCounted G j x₀.shore).2+out.2+12)

theorem solve_with_fuel_refines {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j) (fuel : Nat) :
    eraseResult (solveWithFuel G ha j model fuel).1 =
      standardBranchSolveWithFuel executableCutEngine G ha j fuel := by
  unfold solveWithFuel standardBranchSolveWithFuel
  dsimp only
  split
  · rename_i hs
    have h := model.refines zeroStoredParameter
    rw [hs] at h
    have hb : branchResidualSolve executableCutEngine G j 0 1 = none := h.symm
    split
    · rfl
    · rename_i U hu
      rw [hb] at hu
      cases hu
  · rename_i U hs
    have h := model.refines zeroStoredParameter
    rw [hs] at h
    have hb : branchResidualSolve executableCutEngine G j 0 1 =
        some (OracleRAM.shoreValue U) := h.symm
    split
    · rename_i hu
      rw [hb] at hu
      cases hu
    · rename_i W hw
      have he : OracleRAM.shoreValue U = W := Option.some.inj (hb.symm.trans hw)
      subst W
      let x₀ := pointOfResult G ha j model zeroStoredParameter U hs
      let hne : ∃ V, BranchDomain G j V := ⟨x₀.erase.val,x₀.feasible⟩
      let p := initialStandardParameter G ha j x₀.erase.val x₀.feasible
      have hl := loop_refines G ha j model hne fuel p
      have ho := congrArg (fun out : Option (StoredParameter × BranchPoint G j) =>
        out.map (fun answer => (answer.1,answer.2.val))) hl
      simpa only [eraseResult,eraseOutput,Option.map_map,Point.erase,Function.comp_def,
        x₀,p,pointOfResult] using ho

def solverBudget (fuel C S : Nat) : Nat := (fuel+2)*(C+5*S+40)

theorem solve_with_fuel_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j) (fuel : Nat) :
    (solveWithFuel G ha j model fuel).2 ≤ solverBudget fuel model.operationBound
      (OracleRAM.scalarBudget n G.support.length model.readBound) := by
  have hf := model.operations_le zeroStoredParameter
  have hB : model.operationBound+3 ≤ solverBudget fuel model.operationBound
      (OracleRAM.scalarBudget n G.support.length model.readBound) := by
    have hm := Nat.mul_le_mul_right
      (model.operationBound+5*OracleRAM.scalarBudget n G.support.length model.readBound+40)
      (show 1 ≤ fuel+2 by omega)
    simp only [Nat.one_mul] at hm
    unfold solverBudget
    omega
  unfold solveWithFuel
  dsimp only
  split
  · omega
  · rename_i U hs
    let x₀ := pointOfResult G ha j model zeroStoredParameter U hs
    let hne : ∃ W, BranchDomain G j W := ⟨x₀.erase.val,x₀.feasible⟩
    let p := initialStandardParameter G ha j x₀.erase.val x₀.feasible
    have hscalar := OracleRAM.branch_scalars_counted_bound G j x₀.shore
      model.readBound x₀.bounded
    have hl := loop_operations G ha j model hne fuel p
    have hm := Nat.mul_le_mul_left (fuel+1)
      (show roundBudget model.operationBound
        (OracleRAM.scalarBudget n G.support.length model.readBound) ≤
        model.operationBound+5*OracleRAM.scalarBudget n G.support.length model.readBound+40 by
          unfold roundBudget; omega)
    have he : solverBudget fuel model.operationBound
        (OracleRAM.scalarBudget n G.support.length model.readBound) =
        (fuel+1)*(model.operationBound+5*OracleRAM.scalarBudget n G.support.length model.readBound+40)+
        (model.operationBound+5*OracleRAM.scalarBudget n G.support.length model.readBound+40) := by
      unfold solverBudget
      rw [show fuel+2 = (fuel+1)+1 by omega,Nat.add_mul,Nat.one_mul]
    rw [he]
    change (model.solve zeroStoredParameter).2+
      3*(OracleRAM.branchScalarsCounted G j x₀.shore).2+
      (loop G ha j model hne fuel p).2+12 ≤ _
    omega

theorem solve_with_fuel_lookup_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j) (fuel : Nat)
    (answer : StoredParameter × OracleRAM.CountedShore n)
    (hout : (solveWithFuel G ha j model fuel).1 = some answer) :
    ∀ v, (answer.2 v).2 ≤ model.readBound := by
  unfold solveWithFuel at hout
  dsimp only at hout
  split at hout
  · cases hout
  · obtain ⟨out,_,he⟩ := Option.map_eq_some_iff.mp hout
    subst answer
    exact out.2.bounded

end StandardRAM
end Paper2
