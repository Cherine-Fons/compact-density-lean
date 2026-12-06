import Paper2.StandardIteration
import Paper2.StoredBranchLoop

/-! Appendix A's literal integer-pair loop.  It queries the residual oracle at
zero for feasibility, starts from (C+H,H), and thereafter resets to (C,H).
No reflected query or gcd normalization occurs. -/
namespace Paper2

def initialStandardParameter {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) : StoredParameter where
  numerator := branchC G j U + branchH G j U
  denominator := (branchH G j U).toNat
  denominator_pos := by have := branch_denominator_pos G ha j U hU; omega

theorem initial_standard_parameter_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    (initialStandardParameter G ha j U hU).value = branchRatio G j U+1 := by
  have hh := branch_denominator_pos G ha j U hU
  unfold initialStandardParameter StoredParameter.value
  rw [Int.toNat_of_nonneg (by omega)]
  exact shifted_standard_point_representation G ha j U hU

theorem initial_standard_parameter_fields {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    (initialStandardParameter G ha j U hU).numerator = branchC G j U+branchH G j U ∧
    ((initialStandardParameter G ha j U hU).denominator : Int) = branchH G j U := by
  have hh := branch_denominator_pos G ha j U hU
  exact ⟨rfl,by change ((branchH G j U).toNat : Int) = _; omega⟩

theorem standard_parameter_fractional_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (x : BranchPoint G j) :
    (standardBranchParameter G ha j x.val x.property).value =
      Fractional.ratio (rationalBranchC G j) (rationalBranchH G j) x.val := by
  rw [standard_branch_parameter_value,fractional_branch_ratio_identity]

def standardStoredLoop (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    Nat → StoredParameter → Option (StoredParameter × BranchPoint G j)
  | 0, _ => none
  | fuel+1, p =>
    let x := certifiedBranchOracle engine G ha j hne p
    if clearedResidual G j p.numerator p.denominator x.val = 0 then some (p,x)
    else standardStoredLoop engine G ha j hne fuel
      (standardBranchParameter G ha j x.val x.property)

theorem standard_stored_loop_some_correct (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter)
    (out : StoredParameter × BranchPoint G j)
    (hout : standardStoredLoop engine G ha j hne fuel p = some out) :
    Fractional.OptimalRatio (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
      out.1.value out.2.val := by
  induction fuel generalizing p out with
  | zero => simp [standardStoredLoop] at hout
  | succ fuel ih =>
    let x := certifiedBranchOracle engine G ha j hne p
    change (if clearedResidual G j p.numerator p.denominator x.val = 0 then some (p,x)
      else standardStoredLoop engine G ha j hne fuel
        (standardBranchParameter G ha j x.val x.property)) = some out at hout
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · have he : (p,x) = out := by
        simpa only [hz,ite_true,Option.some.injEq] using hout
      subst out
      exact (Fractional.zero_residual_iff_optimal _ _ _
        (branch_positive_rational_denominators G ha j) p.value x.val
        (certified_branch_oracle_minimizes engine G ha j hne p)).mp
          ((cleared_residual_zero_iff G j p x.val).mp hz)
    · apply ih (standardBranchParameter G ha j x.val x.property) out
      simpa only [hz,ite_false] using hout

theorem standard_reset_nonpositive (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (x : BranchPoint G j) :
    let p := standardBranchParameter G ha j x.val x.property
    Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value
      (certifiedBranchOracle engine G ha j hne p).val ≤ 0 := by
  exact stored_branch_initial_nonpositive engine G ha j hne x

theorem standard_initial_negative (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (x : BranchPoint G j) :
    let p := initialStandardParameter G ha j x.val x.property
    Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value
      (certifiedBranchOracle engine G ha j hne p).val < 0 := by
  dsimp only
  have hv : (initialStandardParameter G ha j x.val x.property).value =
      Fractional.ratio (rationalBranchC G j) (rationalBranchH G j) x.val+1 := by
    rw [initial_standard_parameter_value,fractional_branch_ratio_identity]
  have hm := certified_branch_oracle_minimizes engine G ha j hne
    (initialStandardParameter G ha j x.val x.property)
  rw [hv] at hm ⊢
  exact Fractional.shifted_ratio_initializes _ _ _ (branch_positive_rational_denominators G ha j)
    x.val _ ((mem_branch_shores G j x.val).mpr x.property) hm

/-- Finite termination follows from strict descent in a finite candidate-ratio
rank, independently of the WYZ iteration theorem. -/
theorem standard_stored_loop_terminates (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value
      (certifiedBranchOracle engine G ha j hne p).val ≤ 0)
    (hrank : Fractional.candidateRank (branchShores G j) (rationalBranchC G j)
      (rationalBranchH G j) p.value < fuel) :
    ∃ out, standardStoredLoop engine G ha j hne fuel p = some out ∧
      Fractional.OptimalRatio (branchShores G j) (rationalBranchC G j) (rationalBranchH G j)
        out.1.value out.2.val := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    let x := certifiedBranchOracle engine G ha j hne p
    have hx := certified_branch_oracle_minimizes engine G ha j hne p
    change ∃ out, (if clearedResidual G j p.numerator p.denominator x.val = 0 then some (p,x)
      else standardStoredLoop engine G ha j hne fuel
        (standardBranchParameter G ha j x.val x.property)) = some out ∧ _
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · refine ⟨(p,x),by simp [hz],?_⟩
      exact (Fractional.zero_residual_iff_optimal _ _ _
        (branch_positive_rational_denominators G ha j) p.value x.val hx).mp
          ((cleared_residual_zero_iff G j p x.val).mp hz)
    · have hnt : StoredNonterminal G j p x := by
        refine ⟨hx,?_⟩
        have hne' : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≠ 0 :=
          fun he => hz ((cleared_residual_zero_iff G j p x.val).mpr he)
        grind
      have hd := Fractional.standard_point_decreases _ _ _
        (branch_positive_rational_denominators G ha j) _ _ hnt
      have hr := Fractional.candidate_rank_decreases _ _ _ p.value x.val hx.1 hd
      let q := standardBranchParameter G ha j x.val x.property
      have hq := standard_parameter_fractional_value G ha j x
      obtain ⟨out,ho,hopt⟩ := ih q (standard_reset_nonpositive engine G ha j hne x) (by
        rw [hq]
        omega)
      exact ⟨out,by simpa only [hz,ite_false] using ho,hopt⟩

/-- Full Appendix A execution with a caller-provided fuel budget. The initial
zero query is the sole emptiness test; the returned pair is never reduced. -/
def standardBranchSolveWithFuel (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (fuel : Nat) : Option (StoredParameter × Shore n) :=
  match hs : branchResidualSolve engine G j 0 1 with
  | none => none
  | some U =>
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let hne : ∃ V, BranchDomain G j V := ⟨U,hU⟩
    let p := initialStandardParameter G ha j U hU
    (standardStoredLoop engine G ha j hne fuel p).map (fun out => (out.1,out.2.val))

theorem standard_branch_with_fuel_initial (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (U : Shore n) (hs : branchResidualSolve engine G j 0 1 = some U) :
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let hne : ∃ V, BranchDomain G j V := ⟨U,hU⟩
    standardBranchSolveWithFuel engine G ha j fuel =
      (standardStoredLoop engine G ha j hne fuel (initialStandardParameter G ha j U hU)).map
        (fun out => (out.1,out.2.val)) := by
  dsimp only
  unfold standardBranchSolveWithFuel
  split
  · rename_i hn
    rw [hs] at hn
    cases hn
  · rename_i V hV
    have he : V = U := Option.some.inj (hV.symm.trans hs)
    subst V
    rfl

theorem standard_branch_with_fuel_empty (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (hs : branchResidualSolve engine G j 0 1 = none) :
    standardBranchSolveWithFuel engine G ha j fuel = none := by
  unfold standardBranchSolveWithFuel
  split
  · rfl
  · rename_i U hU
    rw [hs] at hU
    cases hU

theorem standard_branch_with_fuel_some_correct (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (out : StoredParameter × Shore n)
    (hout : standardBranchSolveWithFuel engine G ha j fuel = some out) :
    BranchDomain G j out.2 ∧ out.1.value = branchRatio G j out.2 ∧
      ∀ U, BranchDomain G j U → out.1.value ≤ branchRatio G j U := by
  unfold standardBranchSolveWithFuel at hout
  split at hout
  · cases hout
  · rename_i U hs
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let hne : ∃ V, BranchDomain G j V := ⟨U,hU⟩
    let p := initialStandardParameter G ha j U hU
    change (standardStoredLoop engine G ha j hne fuel p).map (fun answer => (answer.1,answer.2.val)) = some out at hout
    cases hl : standardStoredLoop engine G ha j hne fuel p with
    | none => simp only [hl,Option.map_none] at hout; cases hout
    | some answer =>
      have he : (answer.1,answer.2.val) = out := by
        simpa only [hl,Option.map_some,Option.some.injEq] using hout
      subst out
      have ho := standard_stored_loop_some_correct engine G ha j hne fuel p answer hl
      refine ⟨answer.2.property,?_,?_⟩
      · simpa only [fractional_branch_ratio_identity] using ho.2.1
      · intro V hV
        simpa only [fractional_branch_ratio_identity] using
          ho.2.2 V ((mem_branch_shores G j V).mpr hV)

theorem standard_branch_finite_termination (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) :
    ∃ out, standardBranchSolveWithFuel engine G ha j ((branchShores G j).length+1) = some out ∧
      BranchDomain G j out.2 ∧ out.1.value = branchRatio G j out.2 ∧
        ∀ U, BranchDomain G j U → out.1.value ≤ branchRatio G j U := by
  cases hs : branchResidualSolve engine G j 0 1 with
  | none => exact False.elim ((branch_residual_solve_none_iff engine G ha j 0 1).mp hs hne)
  | some U =>
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let p := initialStandardParameter G ha j U hU
    have hn := Rat.le_of_lt (standard_initial_negative engine G ha j hne ⟨U,hU⟩)
    have hr := Fractional.candidate_rank_le (branchShores G j)
      (rationalBranchC G j) (rationalBranchH G j) p.value
    obtain ⟨out,ho,_⟩ := standard_stored_loop_terminates engine G ha j hne
      ((branchShores G j).length+1) p hn (by omega)
    have hw : standardBranchSolveWithFuel engine G ha j ((branchShores G j).length+1) =
        some (out.1,out.2.val) := by
      rw [standard_branch_with_fuel_initial engine G ha j _ U hs]
      change (standardStoredLoop engine G ha j hne ((branchShores G j).length+1) p).map _ = _
      rw [ho]
      rfl
    exact ⟨_,hw,standard_branch_with_fuel_some_correct engine G ha j _ _ hw⟩

def finiteStandardBranchSolver (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) :=
  standardBranchSolveWithFuel engine G ha j ((branchShores G j).length+1)

theorem finite_standard_branch_none_iff (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    finiteStandardBranchSolver engine G ha j = none ↔ ¬ ∃ U, BranchDomain G j U := by
  constructor
  · intro hn hne
    obtain ⟨out,ho,_⟩ := standard_branch_finite_termination engine G ha j hne
    change standardBranchSolveWithFuel engine G ha j ((branchShores G j).length+1) = none at hn
    rw [hn] at ho
    cases ho
  · intro hn
    have hs := (branch_residual_solve_none_iff engine G ha j 0 1).mpr hn
    exact standard_branch_with_fuel_empty engine G ha j _ hs

/-- Shore projection used when composing the standard alternative with the
existing global branch interface. -/
def standardBranchSolverWithFuel (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (fuel : Nat) : Option (Shore n) :=
  (standardBranchSolveWithFuel engine G ha j fuel).map Prod.snd

end Paper2
