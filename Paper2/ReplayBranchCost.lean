import Paper2.ReplayAtomicCost
import Paper2.BranchSpecificOperationBound

/-! Forward ordered descriptor scan with a cached integer score. -/

namespace Paper2.AtomicReplay
open OracleRAM

private def preferEarlier {α : Type} : Option (α × Int) → Option (α × Int) → Option (α × Int)
  | none, y => y
  | some x, none => some x
  | some x, some y => if x.2 ≤ y.2 then some x else some y

private theorem prefer_earlier_assoc {α : Type} (x y z : Option (α × Int)) :
    preferEarlier (preferEarlier x y) z = preferEarlier x (preferEarlier y z) := by
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      cases z with
      | none =>
        by_cases h : a.2 ≤ b.2 <;> simp [preferEarlier,h]
      | some c =>
        by_cases hab : a.2 ≤ b.2 <;> by_cases hbc : b.2 ≤ c.2 <;> by_cases hac : a.2 ≤ c.2 <;>
          simp [preferEarlier,hab,hbc,hac] <;> omega

private def storedScore {α : Type} (x : α × Int) : Int × Nat := (x.2,1)

private def preferCounted {α : Type} : Option (α × Int) → Option (α × Int) → Option (α × Int) × Nat
  | old, none => (old,1)
  | none, some y => (some y,2)
  | some x, some y =>
    let a := storedScore x
    let b := storedScore y
    (if a.1 ≤ b.1 then some x else some y,a.2+b.2+4)

private theorem prefer_counted_value {α : Type} (x y : Option (α × Int)) :
    (preferCounted x y).1 = preferEarlier x y := by cases x <;> cases y <;> rfl

private theorem prefer_counted_charge {α : Type} (x y : Option (α × Int)) :
    (preferCounted x y).2 ≤ 6 := by cases x <;> cases y <;> simp [preferCounted, storedScore]

private def scanDescriptorsCounted {ι α : Type} (call : ι → Option (α × Int) × Nat) :
    List ι → Option (α × Int) → Option (α × Int) × Nat
  | [], best => (best,1)
  | i :: rest, best =>
    let atom := call i
    let winner := preferCounted best atom.1
    let later := scanDescriptorsCounted call rest winner.1
    (later.1,atom.2+winner.2+later.2+3)

private theorem min_filter_cons {ι α : Type} (f : ι → Option (α × Int)) (a : ι) (xs : List ι) :
    integerMinimum Prod.snd ((a::xs).filterMap f) = preferEarlier (f a) (integerMinimum Prod.snd (xs.filterMap f)) := by
  cases ha : f a with
  | none => simp [ha,preferEarlier]
  | some p =>
    cases ht : integerMinimum Prod.snd (xs.filterMap f) <;> simp [ha,integerMinimum,ht,preferEarlier]

private theorem scan_descriptors_value {ι α : Type} (call : ι → Option (α × Int) × Nat)
    (xs : List ι) (best : Option (α × Int)) :
    (scanDescriptorsCounted call xs best).1 =
      preferEarlier best (integerMinimum Prod.snd (xs.filterMap fun i => (call i).1)) := by
  induction xs generalizing best with
  | nil => cases best <;> rfl
  | cons i xs ih =>
    simp only [scanDescriptorsCounted, ih, prefer_counted_value, prefer_earlier_assoc, min_filter_cons]

private theorem scan_descriptors_charge {ι α : Type} (call : ι → Option (α × Int) × Nat)
    (xs : List ι) (best : Option (α × Int)) (C : Nat) (hC : ∀ i ∈ xs, (call i).2 ≤ C) :
    (scanDescriptorsCounted call xs best).2 ≤ xs.length*(C+9)+1 := by
  induction xs generalizing best with
  | nil => simp [scanDescriptorsCounted]
  | cons i xs ih =>
    have hi := hC i List.mem_cons_self
    have hw := prefer_counted_charge best (call i).1
    have ht := ih (preferCounted best (call i).1).1 (fun k hk => hC k (List.mem_cons_of_mem _ hk))
    simp only [scanDescriptorsCounted,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem scaled_scan_budget (n m r : Nat) :
    atomEnumerationBudget n m + (r*(1000000*(n+4)^3*(m+n+4)^2+9)+1)+4 ≤
      2000000*(r+1)*(n+4)^3*(m+n+4)^2 := by
  unfold atomEnumerationBudget
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  grind

/-- Algorithm 1 enumerates its branch's descriptors, evaluates each guarded cut once,
and immediately compares the recovered integer with the incumbent score. -/
def branchResultCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch) (A : Int) (B : Nat) :
    Option (CountedShore n × Int) × Nat :=
  let atoms := branchAtomsCounted G j
  let answer := scanDescriptorsCounted (atomicResultCounted G j A B) atoms.1 none
  (answer.1,atoms.2+answer.2+4)

theorem branch_result_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch) (A : Int) (B : Nat) :
    (branchResultCounted G j A B).1.map (fun p => (shoreValue p.1,p.2)) = branchResult G j A B := by
  let unwrap := fun p : CountedShore n × Int => (shoreValue p.1,p.2)
  let call := atomicResultCounted G j A B
  have hmap := mapped_filter_map_counted_eq_on call unwrap (atomicResult G j A B) (branchAtoms G j)
    (atomic_result_counted_value G j A B)
  rw [filter_map_counted_value] at hmap
  simp only [branchResultCounted,branch_atoms_counted_value,scan_descriptors_value,preferEarlier]
  change (integerMinimum (fun a => Prod.snd (unwrap a)) _).map unwrap = _
  rw [integer_minimum_map, hmap]; rfl

theorem branch_result_counted_first {n : Nat} (G : CompactInstance n) (j : DensityBranch) (A : Int) (B : Nat)
    (U : CountedShore n) (v : Int) (h : (branchResultCounted G j A B).1 = some (U,v)) :
    FirstScanMinimum (branchAtoms G j) (atomicResult G j A B) Prod.snd (shoreValue U,v) := by
  apply first_scan_minimum
  change branchResult G j A B = _
  rw [← branch_result_counted_value,h]; rfl

private theorem replay_scored_answer {n : Nat} (G : CompactInstance n) (j : DensityBranch) (A : Int) (B : Nat) :
    (branchResultCounted G j A B).1.map (fun p => (shoreValue p.1,p.2)) =
      (executableBranchResidual G j A B).map (fun U => (U,clearedResidual G j A B U)) := by
  rw [branch_result_counted_value,branch_result_eq_counted,branch_residual_counted_value]

theorem branch_result_counted_none_iff {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (A : Int) (B : Nat) :
    (branchResultCounted G j A B).1 = none ↔ ¬ ∃ U, BranchDomain G j U := by
  rw [← executable_branch_residual_none_iff G ha j A B]
  have h := replay_scored_answer G j A B
  cases h1 : (branchResultCounted G j A B).1 <;> cases h2 : executableBranchResidual G j A B <;> simp_all

theorem branch_result_counted_correct {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (A : Int) (B : Nat) (U : CountedShore n) (v : Int)
    (h : (branchResultCounted G j A B).1 = some (U,v)) :
    BranchDomain G j (shoreValue U) ∧ v = clearedResidual G j A B (shoreValue U) ∧
      ∀ W, BranchDomain G j W → v ≤ clearedResidual G j A B W := by
  have he := replay_scored_answer G j A B
  rw [h] at he
  cases hh : executableBranchResidual G j A B with
  | none => simp [hh] at he
  | some W =>
    simp only [hh,Option.map_some,Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨hU,hmin⟩ := executable_branch_residual_correct G ha j A B _ hh
    exact ⟨hU,rfl,hmin⟩

theorem branch_result_counted_lookup {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (U : CountedShore n) (v : Int)
    (h : (branchResultCounted G j A B).1 = some (U,v)) : ∀ k, (U k).2 ≤ 100*(n+4) := by
  simp only [branchResultCounted,branch_atoms_counted_value,scan_descriptors_value,preferEarlier] at h
  obtain ⟨F,hF,hU⟩ := List.mem_filterMap.mp (integer_minimum_mem _ _ _ h)
  exact atomic_result_counted_lookup G j A B F hF U v hU

/-- The setup and empty report take five operations in addition to generating the list. -/
theorem branch_result_counted_empty_list {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (h : branchAtoms G j = []) :
    branchResultCounted G j A B = (none,(branchAtomsCounted G j).2+5) := by
  simp only [branchResultCounted,branch_atoms_counted_value,h,scanDescriptorsCounted]

theorem branch_result_counted_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) : (branchResultCounted G j A B).2 ≤
      288000000 * max 1 (branchAtoms G j).length * (n+3)^3 * (G.support.length+n)^2 := by
  let r := (branchAtoms G j).length
  let m := G.support.length
  have he := branch_atoms_counted_bound G j
  have hs := scan_descriptors_charge (atomicResultCounted G j A B) (branchAtoms G j) none
    (1000000*(n+4)^3*(m+n+4)^2) (atomic_result_counted_operations G j A B)
  have hbase : (branchResultCounted G j A B).2 ≤ 2000000*(r+1)*(n+4)^3*(m+n+4)^2 := by
    apply Nat.le_trans _ (scaled_scan_budget n m r)
    simp only [branchResultCounted,branch_atoms_counted_value]
    exact Nat.add_le_add_right (Nat.add_le_add he hs) 4
  have hdim := DensityRAM.compact_support_dimension_lower_bounds G
  have hgeom := DensityRAM.shifted_graph_factors_le_manuscript n m hdim.1 hdim.2.1
  have hr : r+1 ≤ 2 * max 1 r := by omega
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 2000000 hr) hgeom
  change _ ≤ 288000000 * max 1 r * (n+3)^3 * (m+n)^2
  grind

theorem branch_result_counted_dimensional_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) : (branchResultCounted G j A B).2 ≤
      288000000 * branchFamilyCarrier n G.support.length j * (n+3)^3 * (G.support.length+n)^2 := by
  have hr := branch_family_carrier_bounds G j
  have hmax := Nat.max_le.mpr ⟨hr.2,hr.1⟩
  exact Nat.le_trans (branch_result_counted_operations G j A B) (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmax)))

end Paper2.AtomicReplay
