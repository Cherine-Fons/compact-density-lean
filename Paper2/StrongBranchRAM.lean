import Paper2.StrongBranchSolver
import Paper2.OracleScalarCost
import Paper2.BranchFuelCost

/-! Explicit RAM accounting through the accelerated integer-pair loop. A
costed residual implementation is an interface here and is instantiated by the
concrete parity/flow construction in the final cost-composition module. -/
namespace Paper2
namespace BranchRAM

structure ResidualModel {n : Nat} (G : CompactInstance n) (j : DensityBranch) where
  solve : StoredParameter → Option (OracleRAM.CountedShore n) × Nat
  operationBound : Nat
  readBound : Nat
  refines : ∀ p, (solve p).1.map OracleRAM.shoreValue =
    executableBranchResidual G j p.numerator p.denominator
  operations_le : ∀ p, (solve p).2 ≤ operationBound
  reads_le : ∀ p U, (solve p).1 = some U → ∀ v, (U v).2 ≤ readBound

structure Point {n : Nat} (G : CompactInstance n) (j : DensityBranch) (D : Nat) where
  shore : OracleRAM.CountedShore n
  feasible : BranchDomain G j (OracleRAM.shoreValue shore)
  bounded : ∀ v, (shore v).2 ≤ D

def Point.erase {n : Nat} {G : CompactInstance n} {j : DensityBranch} {D : Nat}
    (x : Point G j D) : BranchPoint G j := ⟨OracleRAM.shoreValue x.shore,x.feasible⟩

def certifiedOracle {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U) (p : StoredParameter) :
    Point G j model.readBound × Nat :=
  let answer := model.solve p
  match hs : answer.1 with
  | some U =>
    let hvalue : executableBranchResidual G j p.numerator p.denominator = some (OracleRAM.shoreValue U) := by
      have h := model.refines p
      rw [hs] at h
      exact h.symm
    (⟨U,(executable_branch_residual_correct G ha j _ _ _ hvalue).1,
      model.reads_le p U hs⟩,answer.2)
  | none => False.elim (by
    have h := model.refines p
    rw [hs] at h
    exact (executable_branch_residual_none_iff G ha j _ _).mp h.symm hne)

theorem certified_oracle_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U)
    (p : StoredParameter) : (certifiedOracle G ha j model hne p).2 ≤ model.operationBound := by
  unfold certifiedOracle
  dsimp only
  split
  · exact model.operations_le p
  · rename_i hs
    have h := model.refines p
    rw [hs] at h
    exact False.elim ((executable_branch_residual_none_iff G ha j _ _).mp h.symm hne)

theorem certified_oracle_refines {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U)
    (p : StoredParameter) :
    (certifiedOracle G ha j model hne p).1.erase =
      certifiedBranchOracle executableCutEngine G ha j hne p := by
  unfold certifiedOracle
  dsimp only
  split
  · rename_i U hs
    have h := model.refines p
    rw [hs] at h
    have hb : branchResidualSolve executableCutEngine G j p.numerator p.denominator =
        some (OracleRAM.shoreValue U) := h.symm
    unfold certifiedBranchOracle
    split
    · rename_i W hw
      have he : OracleRAM.shoreValue U = W := Option.some.inj (hb.symm.trans hw)
      apply Subtype.ext
      exact he
    · rename_i hw
      rw [hb] at hw
      cases hw
  · rename_i hs
    have h := model.refines p
    rw [hs] at h
    exact False.elim ((executable_branch_residual_none_iff G ha j _ _).mp h.symm hne)

inductive StepResult {n : Nat} (G : CompactInstance n) (j : DensityBranch) (D : Nat) where
  | stop (p : StoredParameter) (x : Point G j D)
  | advance (p : StoredParameter) (x : Point G j D)

def StepResult.erase {n : Nat} {G : CompactInstance n} {j : DensityBranch} {D : Nat} :
    StepResult G j D → StoredStepResult G j
  | .stop p x => .stop p x.erase
  | .advance p x => .advance p x.erase

def step {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U)
    (p : StoredParameter) (x : Point G j model.readBound) :
    StepResult G j model.readBound × Nat :=
  let q := standardBranchParameter G ha j x.erase.val x.erase.property
  let standardCost := 2*(OracleRAM.branchScalarsCounted G j x.shore).2+4
  let y := certifiedOracle G ha j model hne q
  let ry := OracleRAM.residualCounted G j q.numerator q.denominator y.1.shore
  if ry.1 = 0 then (.stop q y.1,standardCost+y.2+ry.2+4)
  else
    let r := reflectedParameter p q
    let z := certifiedOracle G ha j model hne r
    let rz := OracleRAM.residualCounted G j r.numerator r.denominator z.1.shore
    let cost := standardCost+y.2+ry.2+z.2+rz.2+20
    if rz.1 = 0 then (.stop r z.1,cost)
    else if rz.1 < 0 then (.advance r z.1,cost)
    else (.advance q y.1,cost)

theorem step_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U)
    (p : StoredParameter) (x : Point G j model.readBound) :
    (step G ha j model hne p x).1.erase =
      storedBranchStep executableCutEngine G ha j hne p x.erase := by
  let q := standardBranchParameter G ha j x.erase.val x.erase.property
  let y := certifiedOracle G ha j model hne q
  let r := reflectedParameter p q
  let z := certifiedOracle G ha j model hne r
  have hy := certified_oracle_refines G ha j model hne q
  have hz := certified_oracle_refines G ha j model hne r
  have hey : OracleRAM.shoreValue y.1.shore =
      (certifiedBranchOracle executableCutEngine G ha j hne q).val := congrArg Subtype.val hy
  have hez : OracleRAM.shoreValue z.1.shore =
      (certifiedBranchOracle executableCutEngine G ha j hne r).val := congrArg Subtype.val hz
  dsimp only [q,r] at hy hz hey hez
  unfold step storedBranchStep
  simp only [OracleRAM.residual_counted_value]
  rw [hey,hez]
  by_cases h₀ : clearedResidual G j q.numerator q.denominator
      (certifiedBranchOracle executableCutEngine G ha j hne q).val = 0
  · dsimp only [q] at h₀
    simp only [h₀,ite_true,StepResult.erase,hy]
  · dsimp only [q] at h₀
    simp only [h₀,ite_false]
    by_cases h₁ : clearedResidual G j r.numerator r.denominator
        (certifiedBranchOracle executableCutEngine G ha j hne r).val = 0
    · dsimp only [q,r] at h₁
      simp only [h₁,ite_true,StepResult.erase,hz]
    · dsimp only [q,r] at h₁
      simp only [h₁,ite_false]
      by_cases h₂ : clearedResidual G j r.numerator r.denominator
          (certifiedBranchOracle executableCutEngine G ha j hne r).val < 0
      · dsimp only [q,r] at h₂
        simp only [h₂,ite_true,StepResult.erase,hz]
      · dsimp only [q,r] at h₂
        simp only [h₂,ite_false,StepResult.erase,hy]

def stepBudget (C S : Nat) : Nat := 2*C+4*S+40

theorem step_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U)
    (p : StoredParameter) (x : Point G j model.readBound) :
    (step G ha j model hne p x).2 ≤ stepBudget model.operationBound
      (OracleRAM.scalarBudget n G.support.length model.readBound) := by
  have hs := OracleRAM.branch_scalars_counted_bound G j x.shore model.readBound x.bounded
  have hy := certified_oracle_operations G ha j model hne
    (standardBranchParameter G ha j x.erase.val x.erase.property)
  have hry := OracleRAM.residual_counted_bound G j
    (standardBranchParameter G ha j x.erase.val x.erase.property).numerator
    (standardBranchParameter G ha j x.erase.val x.erase.property).denominator
    (certifiedOracle G ha j model hne (standardBranchParameter G ha j x.erase.val x.erase.property)).1.shore
    model.readBound (certifiedOracle G ha j model hne _).1.bounded
  have hz := certified_oracle_operations G ha j model hne
    (reflectedParameter p (standardBranchParameter G ha j x.erase.val x.erase.property))
  have hrz := OracleRAM.residual_counted_bound G j
    (reflectedParameter p (standardBranchParameter G ha j x.erase.val x.erase.property)).numerator
    (reflectedParameter p (standardBranchParameter G ha j x.erase.val x.erase.property)).denominator
    (certifiedOracle G ha j model hne (reflectedParameter p
      (standardBranchParameter G ha j x.erase.val x.erase.property))).1.shore
    model.readBound (certifiedOracle G ha j model hne _).1.bounded
  unfold step stepBudget
  dsimp only
  split
  · omega
  · split
    · omega
    · split <;> omega

def eraseOutput {n : Nat} {G : CompactInstance n} {j : DensityBranch} {D : Nat}
    (out : Option (StoredParameter × Point G j D)) : Option (StoredParameter × BranchPoint G j) :=
  out.map (fun result => (result.1,result.2.erase))

def loop {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U) :
    Nat → StoredParameter → Point G j model.readBound →
      Option (StoredParameter × Point G j model.readBound) × Nat
  | 0, _, _ => (none,1)
  | fuel+1, p, x =>
    let residual := OracleRAM.residualCounted G j p.numerator p.denominator x.shore
    if residual.1 = 0 then (some (p,x),residual.2+4) else
      let next := step G ha j model hne p x
      match next.1 with
      | .stop q y => (some (q,y),residual.2+next.2+5)
      | .advance q y =>
        let rest := loop G ha j model hne fuel q y
        (rest.1,residual.2+next.2+rest.2+5)

theorem loop_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U)
    (fuel : Nat) (p : StoredParameter) (x : Point G j model.readBound) :
    eraseOutput (loop G ha j model hne fuel p x).1 =
      storedBranchLoop executableCutEngine G ha j hne fuel p x.erase := by
  induction fuel generalizing p x with
  | zero => rfl
  | succ fuel ih =>
    have hs := step_refines G ha j model hne p x
    simp only [loop,OracleRAM.residual_counted_value,storedBranchLoop]
    change eraseOutput (if clearedResidual G j p.numerator p.denominator x.erase.val = 0 then
        (some (p,x),_) else _).1 = _
    by_cases hz : clearedResidual G j p.numerator p.denominator x.erase.val = 0
    · simp only [hz,ite_true,eraseOutput,Option.map_some]
    · simp only [hz,ite_false]
      cases ht : (step G ha j model hne p x).1 with
      | stop q y =>
        rw [ht] at hs
        rw [← hs]
        rfl
      | advance q y =>
        rw [ht] at hs
        rw [← hs]
        exact ih q y

def loopRoundBudget (C S : Nat) : Nat := 2*C+5*S+64

theorem loop_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (hne : ∃ U, BranchDomain G j U)
    (fuel : Nat) (p : StoredParameter) (x : Point G j model.readBound) :
    (loop G ha j model hne fuel p x).2 ≤ (fuel+1)*loopRoundBudget model.operationBound
      (OracleRAM.scalarBudget n G.support.length model.readBound) := by
  induction fuel generalizing p x with
  | zero => simp only [loop,Nat.zero_add,Nat.one_mul,loopRoundBudget]; omega
  | succ fuel ih =>
    have hr := OracleRAM.residual_counted_bound G j p.numerator p.denominator
      x.shore model.readBound x.bounded
    have hs := step_operations G ha j model hne p x
    have hp : 1 ≤ fuel+1+1 := by omega
    have hm := Nat.mul_le_mul_right (loopRoundBudget model.operationBound
      (OracleRAM.scalarBudget n G.support.length model.readBound)) hp
    simp only [Nat.one_mul] at hm
    have hsmall : (OracleRAM.residualCounted G j p.numerator p.denominator x.shore).2+4 ≤
        loopRoundBudget model.operationBound (OracleRAM.scalarBudget n G.support.length model.readBound) := by
      unfold loopRoundBudget
      omega
    have hround : (OracleRAM.residualCounted G j p.numerator p.denominator x.shore).2+
        (step G ha j model hne p x).2+5 ≤
        loopRoundBudget model.operationBound (OracleRAM.scalarBudget n G.support.length model.readBound) := by
      unfold loopRoundBudget
      unfold stepBudget at hs
      omega
    unfold loop
    dsimp only
    split
    · omega
    · split
      · omega
      · rename_i q y _
        have ht := ih q y
        rw [Nat.add_mul,Nat.one_mul]
        omega

def pointOfResult {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (p : StoredParameter) (U : OracleRAM.CountedShore n)
    (hs : (model.solve p).1 = some U) : Point G j model.readBound where
  shore := U
  feasible := by
    have h := model.refines p
    rw [hs] at h
    exact (executable_branch_residual_correct G ha j _ _ _ h.symm).1
  bounded := model.reads_le p U hs

def solve {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) : Option (OracleRAM.CountedShore n) × Nat :=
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
    (out.1.map (fun result => result.2.shore),first.2+
      2*(OracleRAM.branchScalarsCounted G j x₀.shore).2+x.2+out.2+fuel.2+10)

theorem solve_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) :
    (solve G ha j model).1.map OracleRAM.shoreValue = executableBranchSolver G ha j := by
  unfold solve executableBranchSolver strongBranchSolver
  dsimp only
  simp only [fuel_counted_value]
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
    have hb : branchResidualSolve executableCutEngine G j 0 1 = some (OracleRAM.shoreValue U) := h.symm
    split
    · rename_i hu
      rw [hb] at hu
      cases hu
    · rename_i W hw
      have he : OracleRAM.shoreValue U = W := Option.some.inj (hb.symm.trans hw)
      subst W
      let x₀ := pointOfResult G ha j model zeroStoredParameter U hs
      let hne : ∃ V, BranchDomain G j V := ⟨x₀.erase.val,x₀.feasible⟩
      let p := standardBranchParameter G ha j x₀.erase.val x₀.feasible
      let x := certifiedOracle G ha j model hne p
      have hl := loop_refines G ha j model hne (strongBranchFuel G) p x.1
      have hy := certified_oracle_refines G ha j model hne p
      rw [hy] at hl
      have ho := congrArg (fun out : Option (StoredParameter × BranchPoint G j) =>
        out.map (fun result => result.2.val)) hl
      simpa only [eraseOutput,Option.map_map,Point.erase,Function.comp_def,
        x,p,x₀,pointOfResult] using ho

theorem solve_lookup_bound {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) (U : OracleRAM.CountedShore n)
    (hu : (solve G ha j model).1 = some U) : ∀ v, (U v).2 ≤ model.readBound := by
  unfold solve at hu
  dsimp only at hu
  split at hu
  · cases hu
  · rename_i W hs
    obtain ⟨out,_,he⟩ := Option.map_eq_some_iff.mp hu
    subst U
    exact out.2.bounded

def solverBudget (fuel C S : Nat) : Nat := (fuel+2)*(2*C+7*S+160)

theorem solve_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (model : ResidualModel G j) :
    (solve G ha j model).2 ≤ solverBudget (strongBranchFuel G) model.operationBound
      (OracleRAM.scalarBudget n G.support.length model.readBound) := by
  have hf := model.operations_le zeroStoredParameter
  have hB : model.operationBound+3 ≤ solverBudget (strongBranchFuel G) model.operationBound
      (OracleRAM.scalarBudget n G.support.length model.readBound) := by
    have hm := Nat.mul_le_mul_right (2*model.operationBound+
      7*OracleRAM.scalarBudget n G.support.length model.readBound+160)
      (show 1 ≤ strongBranchFuel G+2 by omega)
    simp only [Nat.one_mul] at hm
    unfold solverBudget
    omega
  unfold solve
  dsimp only
  simp only [fuel_counted_value]
  split
  · omega
  · rename_i U hs
    let x₀ := pointOfResult G ha j model zeroStoredParameter U hs
    let hne : ∃ W, BranchDomain G j W := ⟨x₀.erase.val,x₀.feasible⟩
    let p := standardBranchParameter G ha j x₀.erase.val x₀.feasible
    let x := certifiedOracle G ha j model hne p
    have hscalar := OracleRAM.branch_scalars_counted_bound G j x₀.shore model.readBound x₀.bounded
    have hx := certified_oracle_operations G ha j model hne p
    change x.2 ≤ model.operationBound at hx
    have hl := loop_operations G ha j model hne (strongBranchFuel G) p x.1
    have hsetup := fuel_counted_le_fuel G
    change (model.solve zeroStoredParameter).2+
      2*(OracleRAM.branchScalarsCounted G j x₀.shore).2+x.2+
      (loop G ha j model hne (strongBranchFuel G) p x.1).2+(fuelCounted G).2+10 ≤ _
    have hround : loopRoundBudget model.operationBound
        (OracleRAM.scalarBudget n G.support.length model.readBound) ≤
        2*model.operationBound+7*OracleRAM.scalarBudget n G.support.length model.readBound+100 := by
      unfold loopRoundBudget
      omega
    have hm := Nat.mul_le_mul_left (strongBranchFuel G+1) hround
    have he : solverBudget (strongBranchFuel G) model.operationBound
        (OracleRAM.scalarBudget n G.support.length model.readBound) =
        (strongBranchFuel G+1)*(2*model.operationBound+
          7*OracleRAM.scalarBudget n G.support.length model.readBound+100)+
        60*(strongBranchFuel G+1)+(2*model.operationBound+
          7*OracleRAM.scalarBudget n G.support.length model.readBound+160) := by
      unfold solverBudget
      grind
    rw [he]
    omega

end BranchRAM
end Paper2
