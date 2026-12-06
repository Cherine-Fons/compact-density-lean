import Paper2.AtomicFamilies
import Paper2.ForcedContraction

/-! Exact nonemptiness test and constructive witnesses for atomic parity families. -/

namespace Paper2

def FreeTerminal {n : Nat} (T : Shore n) (I O : List (Fin n)) (v : Fin n) : Prop :=
  T v = true ∧ v ∉ I ∧ v ∉ O

def AtomicFeasible {n : Nat} (T : Shore n) (odd : Bool) (I O : List (Fin n)) : Prop :=
  ForcedDisjoint I O ∧ ((∃ v, FreeTerminal T I O v) ∨
    terminalCount T (listShore I) % 2 = (if odd then 1 else 0))

/-- A shore's terminal count depends only on its membership on terminal vertices. -/
theorem terminal_count_congr {n : Nat} (T U W : Shore n)
    (h : ∀ v, T v = true → U v = W v) : terminalCount T U = terminalCount T W := by
  unfold terminalCount selectedVertices
  rw [List.filter_filter, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro v _
  cases ht : T v with
  | false => simp
  | true => simp [h v ht]

/-- Insert one vertex into a shore. -/
def insertShore {n : Nat} (U : Shore n) (p : Fin n) : Shore n :=
  fun v => if v = p then true else U v

private theorem filter_length_insert_atomic {α : Type} [DecidableEq α]
    (xs : List α) (B : α → Bool) (p : α) (hn : xs.Nodup)
    (hp : p ∈ xs) (hB : B p = false) :
    (xs.filter (fun v => if v = p then true else B v)).length =
      (xs.filter B).length + 1 := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hn
    by_cases hxp : x = p
    · subst x
      have htail : xs.filter (fun v => if v = p then true else B v) = xs.filter B := by
        apply List.filter_congr
        intro v hv
        have hvp : v ≠ p := by intro he; subst v; exact hnd.1 hv
        simp [hvp]
      simp only [List.filter_cons, hB, ite_true, Bool.false_eq_true,
        ite_false, List.length_cons, htail]
    · have hp' : p ∈ xs := by
        rcases List.mem_cons.mp hp with he | he
        · exact False.elim (hxp he.symm)
        · exact he
      have ht := ih hnd.2 hp'
      cases hb : B x <;> simp [hxp, hb] at ht ⊢ <;> omega

/-- Adding a previously absent terminal increases the actual cardinality by one. -/
theorem terminal_count_insert {n : Nat} (T U : Shore n) (p : Fin n)
    (hT : T p = true) (hU : U p = false) :
    terminalCount T (insertShore U p) = terminalCount T U + 1 := by
  have h := filter_length_insert_atomic (List.finRange n) (fun v => T v && U v) p
    (List.nodup_finRange n) (List.mem_finRange p) (by simp [hT, hU])
  have heq : (fun v => T v && insertShore U p v) =
      (fun v => if v = p then true else T v && U v) := by
    funext v
    by_cases hv : v = p
    · subst v; simp [insertShore, hT]
    · simp [insertShore, hv]
  unfold terminalCount selectedVertices
  rw [List.filter_filter, List.filter_filter, heq]
  exact h

private theorem forced_base_membership {n : Nat} (I O : List (Fin n))
    (hd : ForcedDisjoint I O) :
    (∀ v ∈ I, listShore I v = true) ∧ (∀ v ∈ O, listShore I v = false) := by
  constructor
  · intro v hv; simp [listShore, hv]
  · intro v hv
    have hi : v ∉ I := by intro hi; exact hd v hi hv
    simp [listShore, hi]

private theorem forced_insert_membership {n : Nat} (I O : List (Fin n))
    (hd : ForcedDisjoint I O) (p : Fin n) (hp : p ∉ O) :
    (∀ v ∈ I, insertShore (listShore I) p v = true) ∧
      (∀ v ∈ O, insertShore (listShore I) p v = false) := by
  have hb := forced_base_membership I O hd
  constructor
  · intro v hv
    by_cases he : v = p <;> simp [insertShore, he, hb.1 v hv]
  · intro v hv
    have he : v ≠ p := by intro he; subst v; exact hp hv
    simp [insertShore, he, hb.2 v hv]

/-- Exact nonemptiness criterion from the manuscript, with an explicit witness
formed from forced-inside vertices and at most one free terminal. -/
theorem atomic_nonempty_iff {n : Nat} (T : Shore n) (odd : Bool) (I O : List (Fin n)) :
    (∃ U, AtomicFamily T odd I O U) ↔ AtomicFeasible T odd I O := by
  classical
  constructor
  · rintro ⟨U, hU⟩
    have hd : ForcedDisjoint I O := by
      intro v hi ho
      have ht := hU.1 v hi
      have hf := hU.2.1 v ho
      simp [ht] at hf
    refine ⟨hd, ?_⟩
    by_cases hf : ∃ v, FreeTerminal T I O v
    · exact Or.inl hf
    · right
      have heq : ∀ v, T v = true → U v = listShore I v := by
        intro v ht
        by_cases hi : v ∈ I
        · simp [listShore, hi, hU.1 v hi]
        · have ho : v ∈ O := by
            by_cases ho : v ∈ O
            · exact ho
            · exact False.elim (hf ⟨v, ht, hi, ho⟩)
          simp [listShore, hi, hU.2.1 v ho]
      have hc := terminal_count_congr T U (listShore I) heq
      rw [← hc]
      exact hU.2.2
  · rintro ⟨hd, hcase⟩
    have hb := forced_base_membership I O hd
    by_cases hpar : terminalCount T (listShore I) % 2 = (if odd then 1 else 0)
    · exact ⟨listShore I, hb.1, hb.2, hpar⟩
    · have hf : ∃ v, FreeTerminal T I O v := by
        rcases hcase with hf | hp
        · exact hf
        · exact False.elim (hpar hp)
      obtain ⟨p, ht, hi, ho⟩ := hf
      have hins := forced_insert_membership I O hd p ho
      have hc := terminal_count_insert T (listShore I) p ht (by simp [listShore, hi])
      refine ⟨insertShore (listShore I) p, hins.1, hins.2, ?_⟩
      cases odd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> omega

def forcedDisjointTest {n : Nat} (I O : List (Fin n)) : Bool :=
  I.all (fun v => decide (v ∉ O))

def freeTerminalTest {n : Nat} (T : Shore n) (I O : List (Fin n)) (v : Fin n) : Bool :=
  T v && !(decide (v ∈ I)) && !(decide (v ∈ O))

@[simp] theorem forced_disjoint_test_iff {n : Nat} (I O : List (Fin n)) :
    forcedDisjointTest I O = true ↔ ForcedDisjoint I O := by
  simp [forcedDisjointTest, ForcedDisjoint]

@[simp] theorem free_terminal_test_iff {n : Nat} (T : Shore n)
    (I O : List (Fin n)) (v : Fin n) :
    freeTerminalTest T I O v = true ↔ FreeTerminal T I O v := by
  simp [freeTerminalTest, FreeTerminal, and_assoc]

/-- Computable atomic witness: all forced-inside vertices, with at most one
free terminal added to correct parity. Failure means the atomic family is empty. -/
def atomicSeed {n : Nat} (T : Shore n) (odd : Bool) (I O : List (Fin n)) :
    Option (Shore n) :=
  if forcedDisjointTest I O then
    if terminalCount T (listShore I) % 2 = (if odd then 1 else 0) then
      some (listShore I)
    else
      ((List.finRange n).find? (freeTerminalTest T I O)).map
        (fun p => insertShore (listShore I) p)
  else none

private theorem find_free_none_iff {n : Nat} (T : Shore n) (I O : List (Fin n)) :
    (List.finRange n).find? (freeTerminalTest T I O) = none ↔
      ¬ ∃ v, FreeTerminal T I O v := by
  rw [List.find?_eq_none]
  constructor
  · intro h
    rintro ⟨v, hv⟩
    exact h v (List.mem_finRange v) ((free_terminal_test_iff T I O v).mpr hv)
  · intro h v _ hv
    exact h ⟨v, (free_terminal_test_iff T I O v).mp hv⟩

/-- Every successful computable seed satisfies the exact atomic family. -/
theorem atomic_seed_correct {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (U : Shore n) (h : atomicSeed T odd I O = some U) :
    AtomicFamily T odd I O U := by
  by_cases hd : forcedDisjointTest I O = true
  · have hdisjoint := (forced_disjoint_test_iff I O).mp hd
    by_cases hp : terminalCount T (listShore I) % 2 = (if odd then 1 else 0)
    · simp only [atomicSeed, hd, ite_true, hp, Option.some.injEq] at h
      subst U
      have hm := forced_base_membership I O hdisjoint
      exact ⟨hm.1, hm.2, hp⟩
    · simp only [atomicSeed, hd, ite_true, hp, ite_false] at h
      cases hf : (List.finRange n).find? (freeTerminalTest T I O) with
      | none => simp [hf] at h
      | some p =>
        simp only [hf, Option.map_some, Option.some.injEq] at h
        subst U
        have hfree := (free_terminal_test_iff T I O p).mp (List.find?_some hf)
        have hm := forced_insert_membership I O hdisjoint p hfree.2.2
        have hc := terminal_count_insert T (listShore I) p hfree.1
          (by simp [listShore, hfree.2.1])
        refine ⟨hm.1, hm.2, ?_⟩
        cases odd <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> omega
  · simp [atomicSeed, hd] at h

/-- The computable seed reports emptiness exactly, not merely failure of a search. -/
theorem atomic_seed_none_iff {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) :
    atomicSeed T odd I O = none ↔ ¬ ∃ U, AtomicFamily T odd I O U := by
  rw [atomic_nonempty_iff]
  by_cases hd : forcedDisjointTest I O = true
  · have hdisjoint := (forced_disjoint_test_iff I O).mp hd
    by_cases hp : terminalCount T (listShore I) % 2 = (if odd then 1 else 0)
    · simp [atomicSeed, hd, hp, AtomicFeasible, hdisjoint]
    · simp only [atomicSeed, hd, ite_true, hp, ite_false, Option.map_eq_none_iff,
        find_free_none_iff, AtomicFeasible, hdisjoint, or_false, true_and]
  · have hdisjoint : ¬ ForcedDisjoint I O := by
      intro hdd
      exact hd ((forced_disjoint_test_iff I O).mpr hdd)
    simp [atomicSeed, hd, AtomicFeasible, hdisjoint]

end Paper2
