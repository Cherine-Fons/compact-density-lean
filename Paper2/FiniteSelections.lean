import Paper2.FixedShoreTheorem

/-!
Finite semantic selection tools for the global density specification.

Enumerating all Boolean shores is exponential in the number of vertices.
This module supplies finite existence and maximum semantics, not the
manuscript's strongly polynomial algorithm or an operation-count claim.
-/

namespace Paper2

/-- Every Boolean shore, including the empty and whole vertex sets. -/
def allShores : (n : Nat) → List (Shore n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allShores n).flatMap fun U => [Fin.cases false U, Fin.cases true U]

/-- The finite enumeration contains every shore. -/
theorem mem_allShores {n : Nat} (U : Shore n) : U ∈ allShores n := by
  induction n with
  | zero =>
    have hU : U = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    simp [allShores, hU]
  | succ n ih =>
    let tail : Shore n := fun i => U i.succ
    have ht : tail ∈ allShores n := ih tail
    have heq : U = Fin.cases (U 0) tail := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    rw [heq]
    apply List.mem_flatMap.mpr
    refine ⟨tail, ht, ?_⟩
    cases U 0 <;> simp

/-- A finite-list argmax, with no candidate when the list is empty. -/
def finiteArgmax {α : Type} (score : α → Rat) : List α → Option α
  | [] => none
  | a :: as =>
      match finiteArgmax score as with
      | none => some a
      | some b => if score a ≤ score b then some b else some a

theorem finiteArgmax_none_iff {α : Type} (score : α → Rat) (xs : List α) :
    finiteArgmax score xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [finiteArgmax]
  | cons a as =>
    simp only [finiteArgmax]
    split
    · simp
    · split <;> simp

/-- Every returned maximizer is a member of the supplied list. -/
theorem finiteArgmax_mem {α : Type} (score : α → Rat) (xs : List α)
    (a : α) (h : finiteArgmax score xs = some a) : a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [finiteArgmax] at h
  | cons b bs ih =>
    simp only [finiteArgmax] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · rename_i c hc
      split at h
      · cases h
        exact List.mem_cons_of_mem b (ih _ hc)
      · cases h
        exact List.mem_cons_self

/-- Every list member's score is at most the returned maximum. -/
theorem finiteArgmax_dominates {α : Type} (score : α → Rat) (xs : List α)
    (a : α) (h : finiteArgmax score xs = some a) :
    ∀ x ∈ xs, score x ≤ score a := by
  induction xs generalizing a with
  | nil => simp [finiteArgmax] at h
  | cons b bs ih =>
    simp only [finiteArgmax] at h
    split at h
    · rename_i hn
      cases h
      have hbs : bs = [] := (finiteArgmax_none_iff score bs).mp hn
      subst bs
      simp
    · rename_i c hc
      split at h
      · rename_i hbc
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with hxb | hxs
        · subst x
          exact hbc
        · exact ih _ hc x hxs
      · rename_i hbc
        have hcb : score c ≤ score b := by
          rcases Rat.le_total (a := score b) (b := score c) with hbc' | hcb
          · exact False.elim (hbc hbc')
          · exact hcb
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with hxb | hxs
        · subst x
          exact Rat.le_refl
        · exact Rat.le_trans (ih c hc x hxs) hcb

end Paper2
