import Paper2.AtomicCutReduction
import Paper2.AtomicEnumeration
import Paper2.IntegerMinimization

/-! Executable aggregation of exact atomic residual solutions. The atomic-solver
contract is an explicit hypothesis, to be discharged by the cut/flow modules. -/
namespace Paper2

def AtomicResidualSolverSpec {n : Nat} (score : Shore n → Int)
    (solve : AtomicDescriptor n → Option (Shore n)) : Prop :=
  (∀ F, solve F = none ↔ ¬ ∃ U, F.Accepts U) ∧
  ∀ F U, solve F = some U → F.Accepts U ∧ ∀ W, F.Accepts W → score U ≤ score W

def branchResidualCandidates {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (solve : AtomicDescriptor n → Option (Shore n)) : List (Shore n) :=
  (branchAtoms G j).filterMap solve

def aggregateBranchResidual {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (solve : AtomicDescriptor n → Option (Shore n)) : Option (Shore n) :=
  integerMinimum (clearedResidual G j A B) (branchResidualCandidates G j solve)

theorem branch_residual_candidate_feasible {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (score : Shore n → Int)
    (solve : AtomicDescriptor n → Option (Shore n))
    (hs : AtomicResidualSolverSpec score solve) (U : Shore n)
    (hU : U ∈ branchResidualCandidates G j solve) : BranchDomain G j U := by
  obtain ⟨F,hF,hFU⟩ := List.mem_filterMap.mp hU
  exact (branch_atomic_union G ha j U).mpr ⟨F,hF,(hs.2 F U hFU).1⟩

theorem branch_residual_candidates_empty_iff {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (score : Shore n → Int)
    (solve : AtomicDescriptor n → Option (Shore n))
    (hs : AtomicResidualSolverSpec score solve) :
    branchResidualCandidates G j solve = [] ↔ ¬ ∃ U, BranchDomain G j U := by
  constructor
  · intro he ⟨U,hU⟩
    obtain ⟨F,hF,hFU⟩ := (branch_atomic_union G ha j U).mp hU
    cases hsolve : solve F with
    | none => exact (hs.1 F).mp hsolve ⟨U,hFU⟩
    | some V =>
      have hm : V ∈ branchResidualCandidates G j solve :=
        List.mem_filterMap.mpr ⟨F,hF,hsolve⟩
      simp [he] at hm
  · intro he
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro U hU
    exact he ⟨U,branch_residual_candidate_feasible G ha j score solve hs U hU⟩

theorem aggregate_branch_residual_none_iff {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat)
    (solve : AtomicDescriptor n → Option (Shore n))
    (hs : AtomicResidualSolverSpec (clearedResidual G j A B) solve) :
    aggregateBranchResidual G j A B solve = none ↔ ¬ ∃ U, BranchDomain G j U := by
  rw [aggregateBranchResidual, integer_minimum_none_iff]
  exact branch_residual_candidates_empty_iff G ha j _ solve hs

theorem aggregate_branch_residual_correct {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat)
    (solve : AtomicDescriptor n → Option (Shore n))
    (hs : AtomicResidualSolverSpec (clearedResidual G j A B) solve) (U : Shore n)
    (hU : aggregateBranchResidual G j A B solve = some U) :
    BranchDomain G j U ∧ ∀ W, BranchDomain G j W →
      clearedResidual G j A B U ≤ clearedResidual G j A B W := by
  have hm := integer_minimum_mem _ _ U hU
  refine ⟨branch_residual_candidate_feasible G ha j _ solve hs U hm, ?_⟩
  intro W hW
  obtain ⟨F,hF,hFW⟩ := (branch_atomic_union G ha j W).mp hW
  cases hv : solve F with
  | none => exact False.elim ((hs.1 F).mp hv ⟨W,hFW⟩)
  | some V =>
    have hV : V ∈ branchResidualCandidates G j solve := List.mem_filterMap.mpr ⟨F,hF,hv⟩
    exact Int.le_trans (integer_minimum_le _ _ U hU V hV) ((hs.2 F V hv).2 W hFW)

theorem branch_residual_candidate_count {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (solve : AtomicDescriptor n → Option (Shore n)) :
    (branchResidualCandidates G j solve).length ≤ (branchAtoms G j).length :=
  List.length_filterMap_le _ _

end Paper2
