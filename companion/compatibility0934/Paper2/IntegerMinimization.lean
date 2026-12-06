import Std

/-! Exact finite minimization using integer comparisons, with explicit empty results. -/
namespace Paper2

def integerMinimum (score : α → Int) : List α → Option α
  | [] => none
  | x :: xs =>
    match integerMinimum score xs with
    | none => some x
    | some y => if score x ≤ score y then some x else some y

theorem integer_minimum_none_iff (score : α → Int) (xs : List α) :
    integerMinimum score xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [integerMinimum]
  | cons x xs =>
    simp only [integerMinimum]
    cases integerMinimum score xs <;> simp
    split <;> simp_all

theorem integer_minimum_mem (score : α → Int) (xs : List α) (x : α)
    (h : integerMinimum score xs = some x) : x ∈ xs := by
  induction xs generalizing x with
  | nil => simp [integerMinimum] at h
  | cons a xs ih =>
    cases ht : integerMinimum score xs with
    | none =>
      have hx : a = x := by simpa only [integerMinimum, ht, Option.some.injEq] using h
      subst x
      simp
    | some b =>
      by_cases hab : score a ≤ score b
      · have hx : a = x := by simpa only [integerMinimum, ht, hab, ite_true, Option.some.injEq] using h
        subst x
        simp
      · have hx : b = x := by simpa only [integerMinimum, ht, hab, ite_false, Option.some.injEq] using h
        subst x
        exact List.mem_cons_of_mem a (ih b ht)

theorem integer_minimum_le (score : α → Int) (xs : List α) (x : α)
    (h : integerMinimum score xs = some x) : ∀ y ∈ xs, score x ≤ score y := by
  induction xs generalizing x with
  | nil => simp [integerMinimum] at h
  | cons a xs ih =>
    cases ht : integerMinimum score xs with
    | none =>
      have he := (integer_minimum_none_iff score xs).mp ht
      subst xs
      simp only [integerMinimum, Option.some.injEq] at h
      subst x
      intro y hy
      have hya : y = a := by simpa only [List.mem_singleton] using hy
      subst y
      exact Int.le_refl _
    | some b =>
      have hb := ih b ht
      by_cases hab : score a ≤ score b
      · have hx : a = x := by simpa only [integerMinimum, ht, hab, ite_true, Option.some.injEq] using h
        subst x
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Int.le_refl _
        · exact Int.le_trans hab (hb y hy)
      · have hx : b = x := by simpa only [integerMinimum, ht, hab, ite_false, Option.some.injEq] using h
        subst x
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact hb y hy

theorem integer_minimum_exists (score : α → Int) (xs : List α) (hne : xs ≠ []) :
    ∃ x, integerMinimum score xs = some x := by
  cases h : integerMinimum score xs with
  | none => exact False.elim (hne ((integer_minimum_none_iff score xs).mp h))
  | some x => exact ⟨x,rfl⟩

end Paper2
