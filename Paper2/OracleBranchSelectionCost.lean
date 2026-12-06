import Paper2.OracleAtomicCost

/-! Actual atomic calls and residual comparison, including the cost of every
returned-shore query. Atomic descriptor construction is accounted separately. -/

namespace Paper2
namespace OracleRAM

theorem mapped_filter_map_counted_eq_on (f : α → Option β × Nat) (g : β → γ)
    (k : α → Option γ) (xs : List α)
    (h : ∀ a ∈ xs, (f a).1.map g = k a) :
    ((filterMapCounted f xs).1).map g = xs.filterMap k := by
  rw [filter_map_counted_value, List.map_filterMap]
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.filterMap_cons, ha, ht]

def branchCandidatesCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (Fs : List (AtomicDescriptor n)) : List (CountedShore n) × Nat :=
  filterMapCounted (atomicResidualCounted G j A B) Fs

theorem branch_candidates_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) :
    ((branchCandidatesCounted G j A B (branchAtoms G j)).1).map shoreValue =
      branchResidualCandidates G j (atomicResidualSolve executableCutEngine G j A B) :=
  mapped_filter_map_counted_eq_on _ _ _ _ (atomic_residual_counted_value G j A B)

theorem branch_candidates_counted_length {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (Fs : List (AtomicDescriptor n)) :
    (branchCandidatesCounted G j A B Fs).1.length ≤ Fs.length := by
  rw [branchCandidatesCounted, filter_map_counted_value]
  exact List.length_filterMap_le _ _

theorem branch_candidates_counted_lookup {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (U : CountedShore n)
    (hU : U ∈ (branchCandidatesCounted G j A B (branchAtoms G j)).1) :
    ∀ v, (U v).2 ≤ 100*(n+4) := by
  rw [branchCandidatesCounted, filter_map_counted_value] at hU
  obtain ⟨F,hF,hFU⟩ := List.mem_filterMap.mp hU
  exact atomic_residual_counted_lookup G j A B F hF U hFU

theorem branch_candidates_counted_charge {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) :
    (branchCandidatesCounted G j A B (branchAtoms G j)).2 ≤
      (branchAtoms G j).length*(atomicTotalBudget n G.support.length+4)+1 :=
  filter_map_counted_bound _ _ _ (atomic_residual_counted_charge G j A B)

def selectBranchAtomsCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (Fs : List (AtomicDescriptor n)) : Option (CountedShore n) × Nat :=
  let candidates := branchCandidatesCounted G j A B Fs
  let chosen := minimumCounted (residualCounted G j A B) candidates.1
  (chosen.1,candidates.2+chosen.2+4)

theorem select_branch_atoms_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) :
    (selectBranchAtomsCounted G j A B (branchAtoms G j)).1.map shoreValue =
      executableBranchResidual G j A B := by
  simp only [selectBranchAtomsCounted, minimum_counted_value, residual_counted_value]
  rw [integer_minimum_map, branch_candidates_counted_value]
  rfl

theorem select_branch_atoms_counted_lookup {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (U : CountedShore n)
    (hU : (selectBranchAtomsCounted G j A B (branchAtoms G j)).1 = some U) :
    ∀ v, (U v).2 ≤ 100*(n+4) := by
  have hm : U ∈ (branchCandidatesCounted G j A B (branchAtoms G j)).1 :=
    integer_minimum_mem _ _ U ((minimum_counted_value _ _).symm.trans hU)
  exact branch_candidates_counted_lookup G j A B U hm

theorem branch_atom_count_le_carrier {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    (branchAtoms G j).length ≤ atomicFamilyCarrier n G.support.length := by
  have h := total_atomic_count_polynomial G
  unfold atomicFamilyCarrier
  cases j <;> omega

def branchSelectionBudget (n m : Nat) : Nat :=
  atomicFamilyCarrier n m*(atomicTotalBudget n m+2*scalarBudget n m (100*(n+4))+14)+6

theorem select_branch_atoms_counted_charge {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) :
    (selectBranchAtomsCounted G j A B (branchAtoms G j)).2 ≤
      branchSelectionBudget n G.support.length := by
  have hc := branch_candidates_counted_charge G j A B
  have hl := branch_candidates_counted_length G j A B (branchAtoms G j)
  have hm := minimum_counted_bound (residualCounted G j A B)
    (branchCandidatesCounted G j A B (branchAtoms G j)).1
    (scalarBudget n G.support.length (100*(n+4))+3)
    (fun U hU => residual_counted_bound G j A B U (100*(n+4))
      (branch_candidates_counted_lookup G j A B U hU))
  have hp := Nat.mul_le_mul_right (2*(scalarBudget n G.support.length (100*(n+4))+3)+4) hl
  have ha := Nat.mul_le_mul_right
    (atomicTotalBudget n G.support.length+2*scalarBudget n G.support.length (100*(n+4))+14)
    (branch_atom_count_le_carrier G j)
  dsimp only [selectBranchAtomsCounted]
  unfold branchSelectionBudget
  simp only [Nat.mul_add] at *
  omega

end OracleRAM
end Paper2
