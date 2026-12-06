import Paper2.StrongBranchSolver
import Paper2.IntermediateArithmeticBounds

/-! Instrumented query counts and support-specialized binary bounds. The
instrumented loop executes each residual call once and refines the actual
stored-parameter solver; rational normalization is absent from this execution. -/
namespace Paper2

def storedStepCounted (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U)
    (p : StoredParameter) (x : BranchPoint G j) : StoredStepResult G j × Nat :=
  let q := standardBranchParameter G ha j x.val x.property
  let y := certifiedBranchOracle engine G ha j hne q
  if clearedResidual G j q.numerator q.denominator y.val = 0 then (.stop q y,1)
  else
    let r := reflectedParameter p q
    let z := certifiedBranchOracle engine G ha j hne r
    if clearedResidual G j r.numerator r.denominator z.val = 0 then (.stop r z,2)
    else if clearedResidual G j r.numerator r.denominator z.val < 0 then (.advance r z,2)
    else (.advance q y,2)

theorem stored_step_counted_refines (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p : StoredParameter) (x : BranchPoint G j) :
    (storedStepCounted engine G ha j hne p x).1 = storedBranchStep engine G ha j hne p x ∧
    (storedStepCounted engine G ha j hne p x).2 = (storedStepQueries engine G ha j hne p x).length := by
  unfold storedStepCounted storedBranchStep storedStepQueries
  dsimp only
  split
  · simp
  · split
    · simp
    · split <;> simp

def storedLoopCounted (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    Nat → StoredParameter → BranchPoint G j →
      Option (StoredParameter × BranchPoint G j) × Nat
  | 0, _, _ => (none,0)
  | fuel+1, p, x =>
    if clearedResidual G j p.numerator p.denominator x.val = 0 then (some (p,x),0) else
      let step := storedStepCounted engine G ha j hne p x
      match step.1 with
      | .stop q y => (some (q,y),step.2)
      | .advance q y =>
        let rest := storedLoopCounted engine G ha j hne fuel q y
        (rest.1,step.2+rest.2)

theorem stored_loop_counted_refines (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) (x : BranchPoint G j) :
    (storedLoopCounted engine G ha j hne fuel p x).1 = storedBranchLoop engine G ha j hne fuel p x ∧
    (storedLoopCounted engine G ha j hne fuel p x).2 = (storedLoopQueries engine G ha j hne fuel p x).length := by
  induction fuel generalizing p x with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    have hs := stored_step_counted_refines engine G ha j hne p x
    simp only [storedLoopCounted,storedBranchLoop,storedLoopQueries]
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · simp [hz]
    · simp only [hz,ite_false,hs.1]
      cases hstep : storedBranchStep engine G ha j hne p x with
      | stop q y => exact ⟨rfl,hs.2⟩
      | advance q y =>
        have ht := ih q y
        simp [ht.1,ht.2,hs.2]

theorem stored_loop_counted_bound (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) (x : BranchPoint G j) :
    (storedLoopCounted engine G ha j hne fuel p x).2 ≤ 2*fuel := by
  rw [(stored_loop_counted_refines engine G ha j hne fuel p x).2]
  exact stored_loop_query_count engine G ha j hne fuel p x

def strongBranchCounted (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) : Option (Shore n) × Nat :=
  match hs : branchResidualSolve engine G j 0 1 with
  | none => (none,1)
  | some U =>
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let hne : ∃ W, BranchDomain G j W := ⟨U,hU⟩
    let p := standardBranchParameter G ha j U hU
    let x := certifiedBranchOracle engine G ha j hne p
    let out := storedLoopCounted engine G ha j hne (strongBranchFuel G) p x
    (out.1.map (fun result => result.2.val),2+out.2)

theorem strong_branch_counted_refines (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    (strongBranchCounted engine G ha j).1 = strongBranchSolver engine G ha j := by
  unfold strongBranchCounted strongBranchSolver
  split
  · rename_i hs
    split
    · rfl
    · rename_i U hs'
      rw [hs] at hs'
      cases hs'
  · rename_i U hs
    split
    · rename_i hs'
      rw [hs] at hs'
      cases hs'
    · rename_i V hs'
      have he : U = V := Option.some.inj (hs.symm.trans hs')
      subst V
      dsimp only
      rw [(stored_loop_counted_refines engine G ha j _ _ _ _).1]

theorem strong_branch_oracle_call_bound (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    (strongBranchCounted engine G ha j).2 ≤ 2+2*strongBranchFuel G := by
  unfold strongBranchCounted
  split
  · dsimp only
    omega
  · dsimp only
    exact Nat.add_le_add_left (stored_loop_counted_bound engine G ha j _ _ _ _) 2

theorem strong_branch_query_count_formula {n : Nat} (G : CompactInstance n) :
    2+2*strongBranchFuel G =
      4*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)+4 := by
  rw [strong_branch_fuel_formula]
  grind

def strongBranchIntegerBits {n : Nat} (G : CompactInstance n) : Nat :=
  (strongBranchFuel G+2)*(multiplicityInputBits G.support+5)+4

/-- Every cleared-network integer in a queried oracle, including fixed-factor
arithmetic intermediates, is polynomially bounded in the original binary input. -/
theorem strong_branch_query_integer_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (U : Shore n) (hU : BranchDomain G j U)
    (q : StoredParameter)
    (hq : q ∈ storedLoopQueries engine G ha j hne (strongBranchFuel G)
      (standardBranchParameter G ha j U hU)
      (certifiedBranchOracle engine G ha j hne (standardBranchParameter G ha j U hU)))
    (z : Int) (hz : z.natAbs ≤ 3*oracleIntegerBudget G q) :
    signedBitLength z ≤ strongBranchIntegerBits G := by
  obtain ⟨l,hl,hr⟩ := stored_loop_queries_run engine G ha j hne (strongBranchFuel G) 0
    (standardBranchParameter G ha j U hU) _ (.initial U hU)
    (certified_branch_oracle_minimizes engine G ha j hne _)
    (stored_branch_initial_nonpositive engine G ha j hne ⟨U,hU⟩) q hq
  have hb := triple_oracle_budget_bit_bound G ha j l q hr z hz
  have hm := Nat.mul_le_mul_right (multiplicityInputBits G.support+5)
    (show l+2 ≤ strongBranchFuel G+2 by omega)
  unfold strongBranchIntegerBits
  omega

end Paper2
