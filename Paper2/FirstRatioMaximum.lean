import Paper2.FiniteSelections

/-! A rational maximum with a specified witness on equal scores, for the degree scan. -/
namespace Paper2

def firstRatioMaximum {α : Type} (score : α → Rat) : List α → Option α
  | [] => none
  | a :: rest =>
    match firstRatioMaximum score rest with
    | none => some a
    | some b => if score b ≤ score a then some a else some b

theorem firstRatioMaximum_none_iff {α : Type} (score : α → Rat) (xs : List α) :
    firstRatioMaximum score xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [firstRatioMaximum]
  | cons a rest =>
    simp only [firstRatioMaximum]
    split
    · simp
    · split <;> simp

theorem firstRatioMaximum_dominates {α : Type} (score : α → Rat) (xs : List α)
    (v : α) (h : firstRatioMaximum score xs = some v) :
    ∀ x ∈ xs, score x ≤ score v := by
  induction xs generalizing v with
  | nil => simp [firstRatioMaximum] at h
  | cons a rest ih =>
    cases he : firstRatioMaximum score rest with
    | none =>
      have hr := (firstRatioMaximum_none_iff score rest).mp he
      subst rest
      simp [firstRatioMaximum] at h
      subst v
      simp
    | some b =>
      simp only [firstRatioMaximum,he] at h
      split at h
      · rename_i hba
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | ht
        · exact Rat.le_refl
        · exact Rat.le_trans (ih _ he _ ht) hba
      · rename_i hba
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | ht
        · grind
        · exact ih _ he _ ht

end Paper2
