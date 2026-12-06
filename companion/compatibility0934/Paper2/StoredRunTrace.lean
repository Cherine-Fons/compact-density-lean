import Paper2.StoredDKNVBridge
import Paper2.GeometricSequence

/-! Actual accepted-step traces of the unreduced integer implementation.
Only source states of accepted advances are listed; a final zero exit is not
silently counted as a positive-potential state. -/
namespace Paper2

abbrev StoredBranchState {n : Nat} (G : CompactInstance n) (j : DensityBranch) :=
  StoredParameter × BranchPoint G j

inductive StoredAdvanceRun (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) :
    StoredParameter → BranchPoint G j → List (StoredBranchState G j) → Prop
  | nil (p) (x) : StoredAdvanceRun engine G ha j hne p x []
  | cons {p q x y states}
      (nonterminal : StoredNonterminal G j p x)
      (step : storedBranchStep engine G ha j hne p x = .advance q y)
      (tail : StoredAdvanceRun engine G ha j hne q y states) :
      StoredAdvanceRun engine G ha j hne p x ((p,x) :: states)

def storedTracePotentials {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (ρ : Rat) (states : List (StoredBranchState G j)) : List Rat :=
  states.map (fun s => DKNV.potential (rationalBranchC G j) (rationalBranchH G j) ρ s.2.val)

def storedTraceVectors {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (ρ : Rat) (states : List (StoredBranchState G j)) : List (List Int) :=
  states.map (fun s => DKNV.branchPotentialVector G j ρ s.2.val)

theorem stored_run_potentials_positive (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p : StoredParameter) (x : BranchPoint G j)
    (states : List (StoredBranchState G j))
    (hrun : StoredAdvanceRun engine G ha j hne p x states) (ρ : Rat)
    (hroot : DKNV.Root (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) ρ) :
    ∀ a ∈ storedTracePotentials G j ρ states, 0 < a := by
  induction hrun with
  | nil => simp [storedTracePotentials]
  | @cons p q x y states hx hs ht ih =>
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact stored_advance_positive_potential engine G ha j hne p q x y ρ hroot hx hs
    · exact ih a hm

theorem stored_run_two_step_chain (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p : StoredParameter) (x : BranchPoint G j)
    (states : List (StoredBranchState G j))
    (hrun : StoredAdvanceRun engine G ha j hne p x states) (ρ : Rat)
    (hroot : DKNV.Root (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) ρ) :
    DKNV.TwoStepChain (storedTracePotentials G j ρ states) := by
  induction hrun with
  | nil => trivial
  | @cons p q x y states hx hs ht ih =>
    cases ht with
    | nil => trivial
    | @cons _ r _ z rest hy hs' ht' =>
      cases ht' with
      | nil => trivial
      | cons hz hs'' ht'' =>
        exact ⟨stored_two_advances_halve engine G ha j hne p q r x y z ρ hroot hx hs hs', ih⟩

theorem stored_trace_dot_identity {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (ρ : Rat) (states : List (StoredBranchState G j)) :
    DKNV.dotValues (DKNV.branchPotentialWeights G j ρ) (storedTraceVectors G j ρ states) =
      storedTracePotentials G j ρ states := by
  simp only [DKNV.dotValues, storedTraceVectors, storedTracePotentials, List.map_map]
  apply List.map_congr_left
  intro s _
  exact DKNV.branch_potential_ternary_identity G j ρ s.2.val

theorem stored_trace_vector_dimensions {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (ρ : Rat) (states : List (StoredBranchState G j)) :
    ∀ row ∈ storedTraceVectors G j ρ states, row.length = incidenceDimension G ∧
      (∀ z ∈ row, z = -1 ∨ z = 0 ∨ z = 1) := by
  intro row hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨DKNV.branch_potential_vector_length G j ρ s.2.val,
    DKNV.branch_potential_vector_ternary G j ρ s.2.val⟩

/-- Exhausting k units of fuel would exhibit k actual accepted advances. -/
theorem stored_loop_none_produces_run (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) (x : BranchPoint G j)
    (hx : Fractional.Minimizes (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) p.value x.val)
    (hn : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≤ 0)
    (hout : storedBranchLoop engine G ha j hne fuel p x = none) :
    ∃ states, StoredAdvanceRun engine G ha j hne p x states ∧ states.length = fuel := by
  induction fuel generalizing p x with
  | zero => exact ⟨[], .nil p x, rfl⟩
  | succ fuel ih =>
    by_cases hz : clearedResidual G j p.numerator p.denominator x.val = 0
    · simp [storedBranchLoop,hz] at hout
    · have hnt : StoredNonterminal G j p x := by
        refine ⟨hx, ?_⟩
        have hne' : Fractional.residual (rationalBranchC G j) (rationalBranchH G j) p.value x.val ≠ 0 :=
          fun h => hz ((cleared_residual_zero_iff G j p x.val).mpr h)
        grind
      have hc := stored_branch_step_correct engine G ha j hne p x hnt
      cases hs : storedBranchStep engine G ha j hne p x with
      | stop q y => simp [storedBranchLoop,hz,hs] at hout
      | advance q y =>
        rw [hs] at hc
        have ht : storedBranchLoop engine G ha j hne fuel q y = none := by
          simpa only [storedBranchLoop,hz,ite_false,hs] using hout
        obtain ⟨states,hr,hl⟩ := ih q y hc.1.1 (Rat.le_of_lt hc.1.2) ht
        exact ⟨(p,x)::states, .cons hnt hs hr, by simp [hl]⟩

/-- A finite-domain optimum is used solely as a proof witness for the root. -/
theorem branch_residual_root_exists (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) :
    ∃ ρ, DKNV.Root (branchShores G j) (rationalBranchC G j) (rationalBranchH G j) ρ := by
  obtain ⟨out,_,ho⟩ := stored_branch_finite_termination engine G ha j hne
  exact ⟨out.1.value, DKNV.optimal_ratio_is_root _ _ _
    (branch_positive_rational_denominators G ha j) _ _ ho⟩

end Paper2
