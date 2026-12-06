import Paper2.OracleSelectionCost

/-!
An instrumented enumeration of the actual branch atoms. The surplus-vertex
degree scans, capacity tests, every flat-map cell, and the fixed-size subset
enumerator are charged explicitly; no enumeration cost is hidden in a family
cardinality assertion.
-/

namespace Paper2
namespace OracleRAM

variable {α β : Type}

def flatMapCounted (f : α → List β × Nat) : List α → List β × Nat
  | [] => ([],1)
  | a :: as =>
    let current := f a
    let rest := flatMapCounted f as
    (current.1++rest.1,current.2+rest.2+current.1.length+4)

theorem flat_map_counted_value (f : α → List β × Nat) (xs : List α) :
    (flatMapCounted f xs).1 = xs.flatMap (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [flatMapCounted,ih]

theorem flat_map_counted_bound (f : α → List β × Nat) (xs : List α) (C L : Nat)
    (hC : ∀ a ∈ xs, (f a).2 ≤ C) (hL : ∀ a ∈ xs, (f a).1.length ≤ L) :
    (flatMapCounted f xs).2 ≤ xs.length*(C+L+4)+1 := by
  induction xs with
  | nil => simp [flatMapCounted]
  | cons a as ih =>
    have hc := hC a (by simp)
    have hl := hL a (by simp)
    have ht := ih (fun b hb => hC b (by simp [hb])) (fun b hb => hL b (by simp [hb]))
    simp only [flatMapCounted,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The same Pascal recursion and canonical order as `chooseSublists`. -/
def chooseSublistsCounted : Nat → List α → List (List α) × Nat
  | 0, _ => ([[]],2)
  | _+1, [] => ([],1)
  | k+1, x::xs =>
    let left := chooseSublistsCounted k xs
    let prepended := mapCounted (fun ys => (x::ys,2)) left.1
    let right := chooseSublistsCounted (k+1) xs
    (prepended.1++right.1,left.2+prepended.2+right.2+prepended.1.length+5)

theorem choose_sublists_counted_value (k : Nat) (xs : List α) :
    (chooseSublistsCounted k xs).1 = chooseSublists k xs := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [chooseSublistsCounted,chooseSublists,map_counted_value,ih]

theorem choose_sublists_counted_recurrence (k : Nat) (x : α) (xs : List α) :
    (chooseSublistsCounted (k+1) (x::xs)).2 ≤
      (chooseSublistsCounted k xs).2+(chooseSublistsCounted (k+1) xs).2+
        6*binomial xs.length k+6 := by
  have hm := map_counted_bound (fun ys : List α => (x::ys,2))
    (chooseSublistsCounted k xs).1 2 (by intro _ _; exact Nat.le_refl _)
  have hl : (chooseSublistsCounted k xs).1.length = binomial xs.length k := by
    rw [choose_sublists_counted_value k xs,length_choose_sublists]
  rw [hl] at hm
  have hml : (mapCounted (fun ys : List α => (x::ys,2)) (chooseSublistsCounted k xs).1).1.length =
      binomial xs.length k := by
    rw [map_counted_value,List.length_map,hl]
  change (chooseSublistsCounted k xs).2+
    (mapCounted (fun ys => (x::ys,2)) (chooseSublistsCounted k xs).1).2+
    (chooseSublistsCounted (k+1) xs).2+
    (mapCounted (fun ys => (x::ys,2)) (chooseSublistsCounted k xs).1).1.length+5 ≤ _
  rw [hml]
  omega

theorem choose_one_counted_bound (xs : List α) :
    (chooseSublistsCounted 1 xs).2 ≤ 14*xs.length+1 := by
  induction xs with
  | nil => simp [chooseSublistsCounted]
  | cons x xs ih =>
    have h := choose_sublists_counted_recurrence 0 x xs
    have hzero : (chooseSublistsCounted 0 xs).2 = 2 := by simp [chooseSublistsCounted]
    rw [hzero,show binomial xs.length 0 = 1 by simp [binomial],Nat.zero_add] at h
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem choose_two_counted_bound (xs : List α) :
    (chooseSublistsCounted 2 xs).2 ≤ 10*xs.length*xs.length+1 := by
  induction xs with
  | nil => simp [chooseSublistsCounted]
  | cons x xs ih =>
    have h := choose_sublists_counted_recurrence 1 x xs
    have h₁ := choose_one_counted_bound xs
    rw [binomial_one] at h
    simp only [List.length_cons]
    grind

theorem choose_three_counted_bound (xs : List α) :
    (chooseSublistsCounted 3 xs).2 ≤ 8*xs.length*xs.length*xs.length+8*xs.length+1 := by
  induction xs with
  | nil => simp [chooseSublistsCounted]
  | cons x xs ih =>
    have h := choose_sublists_counted_recurrence 2 x xs
    have h₂ := choose_two_counted_bound xs
    have hb := Nat.mul_le_mul_left 6 (binomial_two_le_square xs.length)
    simp only [List.length_cons]
    grind

def surplusVerticesCounted {n : Nat} (G : CompactInstance n) : List (Fin n) × Nat :=
  let answer := filterCounted (fun v =>
    let d := degreeCounted v G.support
    (decide (G.capacity v < d.1),d.2+3)) (List.finRange n)
  (answer.1,answer.2+2*n+2)

theorem surplus_vertices_counted_value {n : Nat} (G : CompactInstance n) :
    (surplusVerticesCounted G).1 = surplusVertices G := by
  simp [surplusVerticesCounted,filter_counted_value,degree_counted_value,surplusVertices]

theorem surplus_vertices_counted_bound {n : Nat} (G : CompactInstance n) :
    (surplusVerticesCounted G).2 ≤ n*(8*G.support.length+10)+3 := by
  have h := filter_counted_bound (fun v : Fin n =>
    let d := degreeCounted v G.support
    (decide (G.capacity v < d.1),d.2+3)) (List.finRange n) (8*G.support.length+4)
    (by intro v _; simp [degree_counted_operations])
  simp only [List.length_finRange] at h
  unfold surplusVerticesCounted
  grind

def largeCapacityVerticesCounted {n : Nat} (G : CompactInstance n) : List (Fin n) × Nat :=
  let answer := filterCounted (fun v => (decide (2 ≤ G.capacity v),3)) (List.finRange n)
  (answer.1,answer.2+2*n+2)

def unitCapacityVerticesCounted {n : Nat} (G : CompactInstance n) : List (Fin n) × Nat :=
  let answer := filterCounted (fun v => (decide (G.capacity v = 1),3)) (List.finRange n)
  (answer.1,answer.2+2*n+2)

theorem large_capacity_vertices_counted_value {n : Nat} (G : CompactInstance n) :
    (largeCapacityVerticesCounted G).1 = largeCapacityVertices G := by
  simp [largeCapacityVerticesCounted,filter_counted_value,largeCapacityVertices]

theorem unit_capacity_vertices_counted_value {n : Nat} (G : CompactInstance n) :
    (unitCapacityVerticesCounted G).1 = unitCapacityVertices G := by
  simp [unitCapacityVerticesCounted,filter_counted_value,unitCapacityVertices]

theorem large_capacity_vertices_counted_bound {n : Nat} (G : CompactInstance n) :
    (largeCapacityVerticesCounted G).2 ≤ 9*n+3 := by
  have h := filter_counted_bound (fun v : Fin n => (decide (2 ≤ G.capacity v),3))
    (List.finRange n) 3 (by intro _ _; exact Nat.le_refl _)
  simp only [List.length_finRange] at h
  unfold largeCapacityVerticesCounted
  dsimp only
  omega

theorem unit_capacity_vertices_counted_bound {n : Nat} (G : CompactInstance n) :
    (unitCapacityVerticesCounted G).2 ≤ 9*n+3 := by
  have h := filter_counted_bound (fun v : Fin n => (decide (G.capacity v = 1),3))
    (List.finRange n) 3 (by intro _ _; exact Nat.le_refl _)
  simp only [List.length_finRange] at h
  unfold unitCapacityVerticesCounted
  dsimp only
  omega

theorem flat_map_counted_length_le (f : α → List β × Nat) (xs : List α) (L : Nat)
    (hL : ∀ a ∈ xs, (f a).1.length ≤ L) :
    (flatMapCounted f xs).1.length ≤ xs.length*L := by
  induction xs with
  | nil => simp [flatMapCounted]
  | cons a as ih =>
    have ha := hL a (by simp)
    have ht := ih (fun b hb => hL b (by simp [hb]))
    simp only [flatMapCounted,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def lowOnePairsCounted {n : Nat} (G : CompactInstance n) (p : Fin n) :
    List (AtomicDescriptor n) × Nat :=
  flatMapCounted (fun e =>
    ([⟨plusTerminals G,false,[p,e.u],[e.v]⟩,
      ⟨plusTerminals G,false,[p,e.v],[e.u]⟩],30)) G.support

theorem low_one_pairs_counted_value {n : Nat} (G : CompactInstance n) (p : Fin n) :
    (lowOnePairsCounted G p).1 = G.support.flatMap (fun e =>
      [⟨plusTerminals G,false,[p,e.u],[e.v]⟩,
       ⟨plusTerminals G,false,[p,e.v],[e.u]⟩]) := flat_map_counted_value _ _

theorem low_one_pairs_counted_bound {n : Nat} (G : CompactInstance n) (p : Fin n) :
    (lowOnePairsCounted G p).2 ≤ 36*G.support.length+1 ∧
      (lowOnePairsCounted G p).1.length ≤ 2*G.support.length := by
  have hC := flat_map_counted_bound (fun e : SupportEdge n =>
    (([⟨plusTerminals G,false,[p,e.u],[e.v]⟩,
      ⟨plusTerminals G,false,[p,e.v],[e.u]⟩] : List (AtomicDescriptor n)),30)) G.support 30 2
    (by intro _ _; exact Nat.le_refl _) (by intro _ _; exact Nat.le_refl _)
  have hL := flat_map_counted_length_le (fun e : SupportEdge n =>
    (([⟨plusTerminals G,false,[p,e.u],[e.v]⟩,
      ⟨plusTerminals G,false,[p,e.v],[e.u]⟩] : List (AtomicDescriptor n)),30)) G.support 2
    (by intro _ _; exact Nat.le_refl _)
  exact ⟨by simpa [lowOnePairsCounted,Nat.mul_comm] using hC,
    by simpa [lowOnePairsCounted,Nat.mul_comm] using hL⟩

def highZeroAtomsCounted {n : Nat} (G : CompactInstance n) : List (AtomicDescriptor n) × Nat :=
  let large := largeCapacityVerticesCounted G
  let unit := unitCapacityVerticesCounted G
  let triples := chooseSublistsCounted 3 unit.1
  let singleAtoms := mapCounted
    (fun a => ((⟨capacityTerminals G,true,[a],[]⟩ : AtomicDescriptor n),10)) large.1
  let tripleAtoms := mapCounted
    (fun I => ((⟨capacityTerminals G,true,I,[]⟩ : AtomicDescriptor n),10)) triples.1
  (singleAtoms.1++tripleAtoms.1,
    large.2+unit.2+triples.2+singleAtoms.2+tripleAtoms.2+singleAtoms.1.length+6)

theorem high_zero_atoms_counted_value {n : Nat} (G : CompactInstance n) :
    (highZeroAtomsCounted G).1 = branchAtoms G .high0 := by
  simp [highZeroAtomsCounted,branchAtoms,map_counted_value,choose_sublists_counted_value,
    large_capacity_vertices_counted_value,unit_capacity_vertices_counted_value]

theorem high_zero_atoms_counted_bound {n : Nat} (G : CompactInstance n) :
    (highZeroAtomsCounted G).2 ≤ 21*n*n*n+40*n+15 := by
  let large := largeCapacityVerticesCounted G
  let unit := unitCapacityVerticesCounted G
  let triples := chooseSublistsCounted 3 unit.1
  let singleAtoms := mapCounted
    (fun a => ((⟨capacityTerminals G,true,[a],[]⟩ : AtomicDescriptor n),10)) large.1
  let tripleAtoms := mapCounted
    (fun I => ((⟨capacityTerminals G,true,I,[]⟩ : AtomicDescriptor n),10)) triples.1
  have hl : large.1.length ≤ n := by
    dsimp only [large]
    rw [large_capacity_vertices_counted_value]
    exact large_capacity_vertices_length_le G
  have hu : unit.1.length ≤ n := by
    dsimp only [unit]
    rw [unit_capacity_vertices_counted_value]
    exact unit_capacity_vertices_length_le G
  have hcube := Nat.mul_le_mul (Nat.mul_le_mul hu hu) hu
  have htlen : triples.1.length ≤ n*n*n := by
    dsimp only [triples]
    rw [choose_sublists_counted_value,length_choose_sublists]
    exact Nat.le_trans (binomial_three_le_cube _) hcube
  have hlarge := large_capacity_vertices_counted_bound G
  have hunit := unit_capacity_vertices_counted_bound G
  have htriples := choose_three_counted_bound unit.1
  have hsingle := map_counted_bound
    (fun a => ((⟨capacityTerminals G,true,[a],[]⟩ : AtomicDescriptor n),10)) large.1 10
    (by intro _ _; exact Nat.le_refl _)
  have htriple := map_counted_bound
    (fun I => ((⟨capacityTerminals G,true,I,[]⟩ : AtomicDescriptor n),10)) triples.1 10
    (by intro _ _; exact Nat.le_refl _)
  have hsinglelen : singleAtoms.1.length = large.1.length := by
    dsimp only [singleAtoms]
    rw [map_counted_value,List.length_map]
  have ht8 := Nat.mul_le_mul_left 8 hcube
  have hu8 := Nat.mul_le_mul_left 8 hu
  have hl13 := Nat.mul_le_mul_right 13 hl
  have ht13 := Nat.mul_le_mul_right 13 htlen
  change large.2+unit.2+triples.2+singleAtoms.2+tripleAtoms.2+singleAtoms.1.length+6 ≤ _
  rw [hsinglelen]
  change large.2 ≤ _ at hlarge
  change unit.2 ≤ _ at hunit
  change triples.2 ≤ _ at htriples
  change singleAtoms.2 ≤ _ at hsingle
  change tripleAtoms.2 ≤ _ at htriple
  grind

def branchAtomsCounted {n : Nat} (G : CompactInstance n) :
    DensityBranch → List (AtomicDescriptor n) × Nat
  | .low0 => ([⟨plusTerminals G,true,[],[]⟩],10)
  | .low1 =>
    let vertices := surplusVerticesCounted G
    let atoms := flatMapCounted (lowOnePairsCounted G) vertices.1
    (atoms.1,vertices.2+atoms.2+5)
  | .high0 => highZeroAtomsCounted G
  | .high1 =>
    let atoms := flatMapCounted (fun e =>
      ([⟨capacityTerminals G,false,[e.u],[e.v]⟩,
        ⟨capacityTerminals G,false,[e.v],[e.u]⟩],30)) G.support
    (atoms.1,atoms.2+2)

theorem branch_atoms_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    (branchAtomsCounted G j).1 = branchAtoms G j := by
  cases j with
  | low0 => rfl
  | low1 => simp [branchAtomsCounted,branchAtoms,flat_map_counted_value,
      low_one_pairs_counted_value,surplus_vertices_counted_value]
  | high0 => exact high_zero_atoms_counted_value G
  | high1 => simp [branchAtomsCounted,branchAtoms,flat_map_counted_value]

theorem low_one_atoms_counted_bound {n : Nat} (G : CompactInstance n) :
    (branchAtomsCounted G .low1).2 ≤ n*(46*G.support.length+15)+9 := by
  have hs := surplus_vertices_counted_bound G
  have hl : (surplusVerticesCounted G).1.length ≤ n := by
    rw [surplus_vertices_counted_value]
    exact surplus_vertices_length_le G
  have hflat := flat_map_counted_bound (lowOnePairsCounted G) (surplusVerticesCounted G).1
    (36*G.support.length+1) (2*G.support.length)
    (fun p _ => (low_one_pairs_counted_bound G p).1)
    (fun p _ => (low_one_pairs_counted_bound G p).2)
  have hm := Nat.mul_le_mul_right (36*G.support.length+1+2*G.support.length+4) hl
  change (surplusVerticesCounted G).2+
    (flatMapCounted (lowOnePairsCounted G) (surplusVerticesCounted G).1).2+5 ≤ _
  grind

theorem high_one_atoms_counted_bound {n : Nat} (G : CompactInstance n) :
    (branchAtomsCounted G .high1).2 ≤ 36*G.support.length+3 := by
  have hflat := flat_map_counted_bound (fun e : SupportEdge n =>
    (([⟨capacityTerminals G,false,[e.u],[e.v]⟩,
      ⟨capacityTerminals G,false,[e.v],[e.u]⟩] : List (AtomicDescriptor n)),30)) G.support 30 2
    (by intro _ _; exact Nat.le_refl _) (by intro _ _; exact Nat.le_refl _)
  dsimp only [branchAtomsCounted]
  omega

def atomEnumerationBudget (n m : Nat) : Nat := 128*(n+1)^3+128*(n+1)*(m+1)

theorem branch_atoms_counted_bound {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    (branchAtomsCounted G j).2 ≤ atomEnumerationBudget n G.support.length := by
  cases j with
  | low0 => unfold branchAtomsCounted atomEnumerationBudget; dsimp only; grind
  | low1 =>
    have h := low_one_atoms_counted_bound G
    unfold atomEnumerationBudget
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    grind
  | high0 =>
    have h := high_zero_atoms_counted_bound G
    change (highZeroAtomsCounted G).2 ≤ _
    unfold atomEnumerationBudget
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    grind
  | high1 =>
    have h := high_one_atoms_counted_bound G
    unfold atomEnumerationBudget
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    grind

end OracleRAM
end Paper2
