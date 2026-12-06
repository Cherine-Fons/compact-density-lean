import Paper2.OracleBranchCost
import Paper2.AtomicFeasibility

/-! Algorithm 1 with the feasibility guard, cut-derived score and ordered
descriptor selection. The counted oracle returns the same shore on ties. -/

namespace Paper2
namespace AtomicReplay

def eligible {n : Nat} (F : AtomicDescriptor n) : Bool :=
  forcedDisjointTest F.inside F.outside &&
  ((List.finRange n).any (freeTerminalTest F.terminals F.inside F.outside) ||
   decide (terminalCount F.terminals (listShore F.inside) % 2 = if F.odd then 1 else 0))

theorem eligible_iff {n : Nat} (F : AtomicDescriptor n) :
    eligible F = true ↔ AtomicFeasible F.terminals F.odd F.inside F.outside := by
  simp [eligible, AtomicFeasible]

def cutResult {n : Nat} (G : CompactInstance n) (j : DensityBranch) (A : Int) (B : Nat)
    (F : AtomicDescriptor n) (X : Shore (contractEnumeration F.inside F.outside).vertices.length) :
    Shore n × Int :=
  (liftShore F.inside F.outside ((contractEnumeration F.inside F.outside).decodeShore X),
    (Cut.capacity (encodedAtomicNetwork G j A B F) X : Int) -
      (clearedNegativeShift G j A B : Int) + clearedResidualConstant j A B)

def atomicResult {n : Nat} (G : CompactInstance n) (j : DensityBranch) (A : Int) (B : Nat)
    (F : AtomicDescriptor n) : Option (Shore n × Int) :=
  if eligible F then (atomicParitySolve executableCutEngine G j A B F).map (cutResult G j A B F)
  else none

theorem atomic_result_eq {n : Nat} (G : CompactInstance n) (j : DensityBranch) (A : Int) (B : Nat)
    (F : AtomicDescriptor n) :
    atomicResult G j A B F = (atomicResidualSolve executableCutEngine G j A B F).map
      (fun U => (U, clearedResidual G j A B U)) := by
  by_cases h : eligible F = true
  · have hd := ((eligible_iff F).mp h).1
    cases hx : atomicParitySolve executableCutEngine G j A B F with
    | none => simp [atomicResult,h,atomicResidualSolve,hd,hx]
    | some X =>
      have hvalid := (encoded_atomic_feasible_iff F X).mp
        (atomic_parity_solve_correct executableCutEngine G j A B F X hx).1
      simp only [atomicResult,h,ite_true,atomicResidualSolve,hd,hx,Option.map_some,
        cutResult,Option.some.injEq,Prod.mk.injEq,true_and,encoded_atomic_cut_value]
      exact (atomic_residual_lift_value G j A B F _ hvalid.1).symm
  · have hnone := (atomic_residual_solve_none_iff executableCutEngine G j A B F).mpr
          (fun hex => h ((eligible_iff F).mpr ((atomic_nonempty_iff _ _ _ _).mp hex)))
    simp [atomicResult,h,hnone]

def branchResult {n : Nat} (G : CompactInstance n) (j : DensityBranch) (A : Int) (B : Nat) :
    Option (Shore n × Int) :=
  integerMinimum Prod.snd ((branchAtoms G j).filterMap (atomicResult G j A B))

theorem branch_result_eq_counted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) :
    branchResult G j A B = ((OracleRAM.branchResidualCounted G j A B).1.map
      OracleRAM.shoreValue).map (fun U => (U, clearedResidual G j A B U)) := by
  rw [OracleRAM.branch_residual_counted_value]
  unfold branchResult executableBranchResidual branchResidualSolve aggregateBranchResidual
  rw [OracleRAM.integer_minimum_map (fun U => (U,clearedResidual G j A B U)) Prod.snd]
  congr 1
  simp only [branchResidualCandidates,List.map_filterMap]
  congr 1
  funext F
  exact atomic_result_eq G j A B F

/-- A selected raw input position has a strictly better score than every
earlier valid candidate and a weakly better score than every later one. -/
def FirstScanMinimum {ι α : Type} (items : List ι) (candidate : ι → Option α)
    (score : α → Int) (a : α) : Prop :=
  ∃ front i rest, items = front ++ i :: rest ∧ candidate i = some a ∧
    (∀ j ∈ front, ∀ b, candidate j = some b → score a < score b) ∧
    (∀ j ∈ rest, ∀ b, candidate j = some b → score a ≤ score b)

private theorem minimum_split {α : Type} (score : α → Int) (xs : List α) (a : α)
    (h : integerMinimum score xs = some a) :
    ∃ front rest, xs = front ++ a :: rest ∧ (∀ b ∈ front, score a < score b) ∧
      (∀ b ∈ rest, score a ≤ score b) := by
  induction xs generalizing a with
  | nil => simp [integerMinimum] at h
  | cons x xs ih =>
    cases hy : integerMinimum score xs with
    | none =>
      have hn := (integer_minimum_none_iff _ _).mp hy
      subst xs
      have hxa : x = a := Option.some.inj (by simpa [integerMinimum] using h)
      subst a
      exact ⟨[],[],by simp⟩
    | some y =>
      by_cases hxy : score x ≤ score y
      · have hxa : x = a := Option.some.inj (by simpa [integerMinimum,hy,hxy] using h)
        subst a
        refine ⟨[],xs,rfl,by simp,?_⟩
        intro b hb
        exact Int.le_trans hxy (integer_minimum_le _ _ y hy b hb)
      · have hya : y = a := Option.some.inj (by simpa [integerMinimum,hy,hxy] using h)
        subst a
        obtain ⟨front,rest,he,hf,hr⟩ := ih y hy
        refine ⟨x :: front,rest,by simp [he],?_,hr⟩
        intro b hb
        rcases List.mem_cons.mp hb with h | h
        · subst b
          omega
        · exact hf b h

theorem first_scan_minimum {ι α : Type} (items : List ι) (candidate : ι → Option α)
    (score : α → Int) (a : α) (h : integerMinimum score (items.filterMap candidate) = some a) :
    FirstScanMinimum items candidate score a := by
  obtain ⟨front,rest,he,hf,hr⟩ := minimum_split score _ a h
  obtain ⟨left,right,hitems,hl,hright⟩ := List.filterMap_eq_append_iff.mp he
  obtain ⟨skipped,i,tail,hi,hs,hc,ht⟩ := List.filterMap_eq_cons_iff.mp hright
  refine ⟨left ++ skipped,i,tail,by rw [hitems,hi,List.append_assoc],hc,?_,?_⟩
  · intro j hj b hb
    rcases List.mem_append.mp hj with hj | hj
    · apply hf b
      rw [← hl]
      exact List.mem_filterMap.mpr ⟨j,hj,hb⟩
    · rw [hs j hj] at hb
      cases hb
  · intro j hj b hb
    apply hr b
    rw [← ht]
    exact List.mem_filterMap.mpr ⟨j,hj,hb⟩

theorem counted_winner_first_descriptor {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (U : Shore n)
    (h : (OracleRAM.branchResidualCounted G j A B).1.map OracleRAM.shoreValue = some U) :
    FirstScanMinimum (branchAtoms G j) (atomicResult G j A B) Prod.snd (U,clearedResidual G j A B U) := by
  apply first_scan_minimum
  change branchResult G j A B = _
  rw [branch_result_eq_counted, h]
  rfl

end AtomicReplay
end Paper2
