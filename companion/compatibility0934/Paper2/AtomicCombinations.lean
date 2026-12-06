import Paper2.AtomicFamilies

/-! Canonical fixed-size sublists and their exact binomial count. -/

namespace Paper2

/-- Pascal's binomial coefficient. This definition uses only natural arithmetic. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

/-- Enumerate k-element sublists in the supplied canonical order. -/
def chooseSublists {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (chooseSublists k xs).map (x :: ·) ++ chooseSublists (k + 1) xs

/-- The enumerator contains precisely the length-k subsequences. -/
theorem mem_choose_sublists {α : Type} (k : Nat) (xs zs : List α) :
    zs ∈ chooseSublists k xs ↔ zs.Sublist xs ∧ zs.length = k := by
  induction xs generalizing k zs with
  | nil =>
    cases k with
    | zero => simp [chooseSublists]
    | succ k =>
      simp only [chooseSublists, List.not_mem_nil, List.sublist_nil, false_iff, not_and]
      intro hz; subst zs; simp
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [chooseSublists, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, hz⟩
        exact List.eq_nil_of_length_eq_zero hz
    | succ k =>
      simp only [chooseSublists, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨ys, hys, rfl⟩ | hzs)
        · obtain ⟨hs, hl⟩ := (ih k ys).mp hys
          exact ⟨hs.cons_cons x, by simp [hl]⟩
        · obtain ⟨hs, hl⟩ := (ih (k+1) zs).mp hzs
          exact ⟨hs.cons x, hl⟩
      · rintro ⟨hs, hl⟩
        rcases List.sublist_cons_iff.mp hs with htail | ⟨ys, heq, htail⟩
        · exact Or.inr ((ih (k+1) zs).mpr ⟨htail, hl⟩)
        · subst zs
          exact Or.inl ⟨ys, (ih k ys).mpr ⟨htail, by simpa using hl⟩, rfl⟩

/-- Exact count, including the empty and too-small input cases. -/
theorem length_choose_sublists {α : Type} (k : Nat) (xs : List α) :
    (chooseSublists k xs).length = binomial xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih => cases k <;> simp [chooseSublists, binomial, ih]

theorem binomial_le_succ (n k : Nat) : binomial n k ≤ binomial (n+1) k := by
  cases k with
  | zero => simp [binomial]
  | succ k => simp only [binomial]; omega

theorem binomial_mono {n m : Nat} (h : n ≤ m) (k : Nat) :
    binomial n k ≤ binomial m k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m h ih => exact Nat.le_trans ih (binomial_le_succ m k)

/-- Members of a canonical combination have no repeated vertices. -/
theorem choose_sublists_member_nodup {α : Type} (k : Nat) (xs zs : List α)
    (hn : xs.Nodup) (hm : zs ∈ chooseSublists k xs) : zs.Nodup :=
  hn.sublist ((mem_choose_sublists k xs zs).mp hm).1

@[simp] theorem binomial_one (n : Nat) : binomial n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binomial, ih, Nat.add_comm]

theorem binomial_two_le_square (n : Nat) : binomial n 2 ≤ n * n := by
  induction n with
  | zero => simp [binomial]
  | succ n ih =>
    rw [binomial]
    rw [binomial_one]
    change n + binomial n 2 ≤ (n+1) * (n+1)
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- The canonical triple count is bounded by a cubic support-dimensional carrier. -/
theorem binomial_three_le_cube (n : Nat) : binomial n 3 ≤ n * n * n := by
  induction n with
  | zero => simp [binomial]
  | succ n ih =>
    rw [binomial]
    have htwo := binomial_two_le_square n
    change binomial n 2 + binomial n 3 ≤ (n+1) * (n+1) * (n+1)
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at *
    omega

end Paper2
