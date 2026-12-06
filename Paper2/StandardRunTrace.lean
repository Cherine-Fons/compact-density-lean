import Paper2.StandardStoredLoop

/-! Query traces for Appendix A. The feasibility query at zero and the final
zero-residual query are included. Source-state extraction separately records
nonterminal iterations, with their exact standard (never reflected) update. -/
namespace Paper2

def standardLoopQueries (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    Nat → StoredParameter → List StoredParameter
  | 0, _ => []
  | fuel+1, p =>
    let x := certifiedBranchOracle engine G ha j hne p
    if clearedResidual G j p.numerator p.denominator x.val = 0 then [p]
    else p :: standardLoopQueries engine G ha j hne fuel
      (standardBranchParameter G ha j x.val x.property)

theorem standard_loop_query_count (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) :
    (standardLoopQueries engine G ha j hne fuel p).length ≤ fuel := by
  induction fuel generalizing p with
  | zero => simp [standardLoopQueries]
  | succ fuel ih =>
    unfold standardLoopQueries
    dsimp only
    split
    · simp
    · simp only [List.length_cons]
      have ht := ih (standardBranchParameter G ha j
        (certifiedBranchOracle engine G ha j hne p).val
        (certifiedBranchOracle engine G ha j hne p).property)
      omega

theorem standard_loop_query_parameter_shape (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p q : StoredParameter)
    (hq : q ∈ standardLoopQueries engine G ha j hne fuel p) :
    q = p ∨ ∃ (U : Shore n) (hU : BranchDomain G j U),
      q = standardBranchParameter G ha j U hU := by
  induction fuel generalizing p with
  | zero => simp [standardLoopQueries] at hq
  | succ fuel ih =>
    let x := certifiedBranchOracle engine G ha j hne p
    change q ∈ (if clearedResidual G j p.numerator p.denominator x.val = 0 then [p]
      else p :: standardLoopQueries engine G ha j hne fuel
        (standardBranchParameter G ha j x.val x.property)) at hq
    split at hq
    · exact Or.inl (List.mem_singleton.mp hq)
    · rcases List.mem_cons.mp hq with he | ht
      · exact Or.inl he
      · rcases ih _ ht with he | he
        · exact Or.inr ⟨x.val,x.property,he⟩
        · exact Or.inr he

theorem standard_loop_queries_nonpositive (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p q : StoredParameter)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value
      (certifiedBranchOracle engine G ha j hne p).val ≤ 0)
    (hq : q ∈ standardLoopQueries engine G ha j hne fuel p) :
    Fractional.residual (rationalBranchC G j) (rationalBranchH G j) q.value
      (certifiedBranchOracle engine G ha j hne q).val ≤ 0 := by
  induction fuel generalizing p with
  | zero => simp [standardLoopQueries] at hq
  | succ fuel ih =>
    let x := certifiedBranchOracle engine G ha j hne p
    change q ∈ (if clearedResidual G j p.numerator p.denominator x.val = 0 then [p]
      else p :: standardLoopQueries engine G ha j hne fuel
        (standardBranchParameter G ha j x.val x.property)) at hq
    split at hq
    · have he := List.mem_singleton.mp hq
      simpa only [he] using hn
    · rcases List.mem_cons.mp hq with he | ht
      · simpa only [he] using hn
      · exact ih _ (standard_reset_nonpositive engine G ha j hne x) ht

theorem standard_stored_output_is_queried (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter)
    (out : StoredParameter × BranchPoint G j)
    (hout : standardStoredLoop engine G ha j hne fuel p = some out) :
    out.1 ∈ standardLoopQueries engine G ha j hne fuel p ∧
      out.2 = certifiedBranchOracle engine G ha j hne out.1 ∧
      clearedResidual G j out.1.numerator out.1.denominator out.2.val = 0 := by
  induction fuel generalizing p out with
  | zero => simp [standardStoredLoop] at hout
  | succ fuel ih =>
    let x := certifiedBranchOracle engine G ha j hne p
    change (if clearedResidual G j p.numerator p.denominator x.val = 0 then some (p,x)
      else standardStoredLoop engine G ha j hne fuel
        (standardBranchParameter G ha j x.val x.property)) = some out at hout
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · have he : (p,x) = out := by simpa only [hz,ite_true,Option.some.injEq] using hout
      subst out
      refine ⟨?_,rfl,hz⟩
      change p ∈ (if clearedResidual G j p.numerator p.denominator x.val = 0 then [p] else _)
      simp [hz]
    · have ht : standardStoredLoop engine G ha j hne fuel
          (standardBranchParameter G ha j x.val x.property) = some out := by
        simpa only [hz,ite_false] using hout
      obtain ⟨hm,he,hr⟩ := ih _ out ht
      refine ⟨?_,he,hr⟩
      change out.1 ∈ (if clearedResidual G j p.numerator p.denominator x.val = 0 then [p]
        else p :: standardLoopQueries engine G ha j hne fuel
          (standardBranchParameter G ha j x.val x.property))
      simp only [hz,ite_false,List.mem_cons]
      exact Or.inr hm

/-- Exhaustion produces an actual standard run of exactly the supplied length.
The bound on such runs is an independent theorem; no complexity premise enters
this correspondence. -/
theorem standard_stored_loop_none_produces_run (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value
      (certifiedBranchOracle engine G ha j hne p).val ≤ 0)
    (hout : standardStoredLoop engine G ha j hne fuel p = none) :
    ∃ states, Fractional.StandardRun (branchShores G j) (rationalBranchC G j)
      (rationalBranchH G j) p.value states ∧ states.length = fuel := by
  induction fuel generalizing p with
  | zero => exact ⟨[],.nil _,rfl⟩
  | succ fuel ih =>
    let x := certifiedBranchOracle engine G ha j hne p
    let q := standardBranchParameter G ha j x.val x.property
    change (if clearedResidual G j p.numerator p.denominator x.val = 0 then some (p,x)
      else standardStoredLoop engine G ha j hne fuel q) = none at hout
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · simp [hz] at hout
    · have hnt : StoredNonterminal G j p x := by
        refine ⟨certified_branch_oracle_minimizes engine G ha j hne p,?_⟩
        have hne' : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≠ 0 :=
          fun he => hz ((cleared_residual_zero_iff G j p x.val).mpr he)
        grind
      have ht : standardStoredLoop engine G ha j hne fuel q = none := by
        simpa only [hz,ite_false] using hout
      obtain ⟨states,hr,hl⟩ := ih q (standard_reset_nonpositive engine G ha j hne x) ht
      have hv := standard_parameter_fractional_value G ha j x
      change Fractional.StandardRun _ _ _ q.value states at hr
      rw [hv] at hr
      exact ⟨(p.value,x.val)::states,.cons hnt hr,by simp [hl]⟩

/-- The complete query list includes the feasibility test even for an empty
branch and includes the terminal zero query for a successful nonempty branch. -/
def standardBranchQueriesWithFuel (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (fuel : Nat) : List StoredParameter :=
  zeroStoredParameter ::
  match hs : branchResidualSolve engine G j 0 1 with
  | none => []
  | some U =>
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let hne : ∃ V, BranchDomain G j V := ⟨U,hU⟩
    standardLoopQueries engine G ha j hne fuel (initialStandardParameter G ha j U hU)

theorem standard_branch_query_count (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat) :
    (standardBranchQueriesWithFuel engine G ha j fuel).length ≤ fuel+1 := by
  unfold standardBranchQueriesWithFuel
  simp only [List.length_cons]
  split
  · simp
  · rename_i U hs
    have hb := standard_loop_query_count engine G ha j ⟨U,(branch_residual_solve_correct engine G ha j 0 1 U hs).1⟩
      fuel (initialStandardParameter G ha j U (branch_residual_solve_correct engine G ha j 0 1 U hs).1)
    omega

theorem standard_branch_query_parameter_shape (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (q : StoredParameter) (hq : q ∈ standardBranchQueriesWithFuel engine G ha j fuel) :
    q = zeroStoredParameter ∨
      (∃ (U : Shore n) (hU : BranchDomain G j U), q = initialStandardParameter G ha j U hU) ∨
      ∃ (U : Shore n) (hU : BranchDomain G j U), q = standardBranchParameter G ha j U hU := by
  unfold standardBranchQueriesWithFuel at hq
  rcases List.mem_cons.mp hq with he | ht
  · exact Or.inl he
  · right
    split at ht
    · simp at ht
    · rename_i U hs
      let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
      have hshape := standard_loop_query_parameter_shape engine G ha j ⟨U,hU⟩ fuel
        (initialStandardParameter G ha j U hU) q ht
      rcases hshape with he | he
      · exact Or.inl ⟨U,hU,he⟩
      · exact Or.inr he

end Paper2
