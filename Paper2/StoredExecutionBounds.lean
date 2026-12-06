import Paper2.StoredRunTrace
import Paper2.OracleBitBounds

/-! Bounds on every actual query, including rejected reflections and zero exits.
The query trace mirrors the executable integer tests and does not evaluate a
reflected query after a standard-point zero exit. -/
namespace Paper2

def storedStepQueries (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U)
    (p : StoredParameter) (x : BranchPoint G j) : List StoredParameter :=
  let q := standardBranchParameter G ha j x.val x.property
  let y := certifiedBranchOracle engine G ha j hne q
  if clearedResidual G j q.numerator q.denominator y.val = 0 then [q]
  else [q,reflectedParameter p q]

theorem stored_step_queries_length (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p : StoredParameter) (x : BranchPoint G j) :
    (storedStepQueries engine G ha j hne p x).length ≤ 2 := by
  unfold storedStepQueries
  dsimp only
  split <;> simp

theorem stored_step_queries_run (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (k : Nat) (p : StoredParameter) (x : BranchPoint G j)
    (hr : BranchParameterRun G ha j k p) (q : StoredParameter)
    (hq : q ∈ storedStepQueries engine G ha j hne p x) :
    BranchParameterRun G ha j (k+1) q := by
  unfold storedStepQueries at hq
  dsimp only at hq
  split at hq
  · have he := List.mem_singleton.mp hq
    rw [he]
    exact .reset hr x.val x.property
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact .reset hr x.val x.property
    · have he := List.mem_singleton.mp hq
      rw [he]
      exact .reflect hr x.val x.property

def storedLoopQueries (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    Nat → StoredParameter → BranchPoint G j → List StoredParameter
  | 0, _, _ => []
  | fuel+1, p, x =>
    if clearedResidual G j p.numerator p.denominator x.val = 0 then [] else
      match storedBranchStep engine G ha j hne p x with
      | .stop _ _ => storedStepQueries engine G ha j hne p x
      | .advance q y => storedStepQueries engine G ha j hne p x ++
          storedLoopQueries engine G ha j hne fuel q y

theorem stored_loop_query_count (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) (x : BranchPoint G j) :
    (storedLoopQueries engine G ha j hne fuel p x).length ≤ 2*fuel := by
  induction fuel generalizing p x with
  | zero => simp [storedLoopQueries]
  | succ fuel ih =>
    have hs := stored_step_queries_length engine G ha j hne p x
    unfold storedLoopQueries
    split
    · simp
    · split
      · omega
      · rename_i q y _
        have ht := ih q y
        simp only [List.length_append]
        omega

theorem stored_loop_queries_run (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel k : Nat) (p : StoredParameter) (x : BranchPoint G j)
    (hr : BranchParameterRun G ha j k p)
    (hx : Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) p.value x.val)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≤ 0)
    (q : StoredParameter) (hq : q ∈ storedLoopQueries engine G ha j hne fuel p x) :
    ∃ l, l ≤ k+fuel ∧ BranchParameterRun G ha j l q := by
  induction fuel generalizing k p x with
  | zero => simp [storedLoopQueries] at hq
  | succ fuel ih =>
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · simp [storedLoopQueries,hz] at hq
    · have hnt : StoredNonterminal G j p x := by
        refine ⟨hx,?_⟩
        have hne' : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≠ 0 :=
          fun h => hz ((cleared_residual_zero_iff G j p x.val).mpr h)
        grind
      have hc := stored_branch_step_correct engine G ha j hne p x hnt
      cases hs : storedBranchStep engine G ha j hne p x with
      | stop r y =>
        have hm : q ∈ storedStepQueries engine G ha j hne p x := by
          simpa only [storedLoopQueries,hz,ite_false,hs] using hq
        exact ⟨k+1,by omega,stored_step_queries_run engine G ha j hne k p x hr q hm⟩
      | advance r y =>
        rw [hs] at hc
        have hm : q ∈ storedStepQueries engine G ha j hne p x ++
            storedLoopQueries engine G ha j hne fuel r y := by
          simpa only [storedLoopQueries,hz,ite_false,hs] using hq
        rcases List.mem_append.mp hm with hm | hm
        · exact ⟨k+1,by omega,stored_step_queries_run engine G ha j hne k p x hr q hm⟩
        · have hr' := stored_step_parameter_run engine G ha j hne k p r x y hr hnt hs
          obtain ⟨l,hl,hrl⟩ := ih (k+1) r y hr' hc.1.1 (Rat.le_of_lt hc.1.2) hm
          exact ⟨l,by omega,hrl⟩

/-- Every queried pair has the same additive-in-iterations binary bound,
whether its reflection is accepted, rejected, or returns a zero residual. -/
theorem stored_loop_query_bit_bound (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel k : Nat) (p : StoredParameter) (x : BranchPoint G j)
    (hr : BranchParameterRun G ha j k p)
    (hx : Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) p.value x.val)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≤ 0)
    (q : StoredParameter) (hq : q ∈ storedLoopQueries engine G ha j hne fuel p x) :
    signedBitLength q.numerator ≤ (k+fuel+1)*(multiplicityInputBits G.support+5)+2 ∧
    magnitudeBitLength (q.denominator : Int) ≤ (k+fuel+1)*(multiplicityInputBits G.support+5)+1 := by
  obtain ⟨l,hl,hrl⟩ := stored_loop_queries_run engine G ha j hne fuel k p x hr hx hn q hq
  have hb := branch_parameter_input_bit_bound G ha j l q hrl
  have hm := Nat.mul_le_mul_right (multiplicityInputBits G.support+5) (show l+1 ≤ k+fuel+1 by omega)
  omega

theorem stored_loop_oracle_integer_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel k : Nat) (p : StoredParameter) (x : BranchPoint G j)
    (hr : BranchParameterRun G ha j k p)
    (hx : Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) p.value x.val)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≤ 0)
    (q : StoredParameter) (hq : q ∈ storedLoopQueries engine G ha j hne fuel p x)
    (z : Int) (hz : z.natAbs ≤ oracleIntegerBudget G q) :
    signedBitLength z ≤ (k+fuel+2)*(multiplicityInputBits G.support+5)+2 := by
  obtain ⟨l,hl,hrl⟩ := stored_loop_queries_run engine G ha j hne fuel k p x hr hx hn q hq
  have hb := oracle_integer_bit_bound G ha j l q hrl z hz
  have hm := Nat.mul_le_mul_right (multiplicityInputBits G.support+5) (show l+2 ≤ k+fuel+2 by omega)
  omega

end Paper2
