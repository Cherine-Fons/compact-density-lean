import Paper2.BoundaryCounts

/-!
Integer interval-sum realizability, with an explicit bridge to the proved
natural-number allocator. This formalizes the mathematical content of the
manuscript's `lem:interval` for nonnegative integer capacity lists (a stronger
statement than positive capacities), including the empty list.

The relation below enforces equal lengths and the original inequalities
`0 ≤ y_i ≤ q_i`. Associating list positions with a graph's boundary edges is
a separate obligation. No algorithmic operation bound is asserted here.
-/

namespace Paper2

/-- Equal-length integer lists with the original coordinate inequalities. -/
inductive IntegerBoundaryBounds : List Int → List Int → Prop
  | nil : IntegerBoundaryBounds [] []
  | cons {y q : Int} {ys qs : List Int} :
      0 ≤ y → y ≤ q → IntegerBoundaryBounds ys qs →
      IntegerBoundaryBounds (y :: ys) (q :: qs)

/-- Casting a natural list into the integers preserves its sum. -/
theorem sum_natCast_list (xs : List Nat) :
    (xs.map (fun n : Nat => (n : Int))).sum = (xs.sum : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih, Int.natCast_add]

/-- The natural encoding round-trips a list of nonnegative integers. -/
theorem map_toNat_natCast_of_nonneg (qs : List Int)
    (hq : ∀ q ∈ qs, 0 ≤ q) :
    (qs.map Int.toNat).map (fun n : Nat => (n : Int)) = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq0 : 0 ≤ q := hq q (by simp)
    have htail : ∀ x ∈ qs, 0 ≤ x := by
      intro x hx
      exact hq x (by simp [hx])
    simp only [List.map_cons]
    rw [Int.toNat_of_nonneg hq0, ih htail]

/-- The natural encoding preserves the sum of a nonnegative integer list. -/
theorem sum_toNat_natCast_of_nonneg (qs : List Int)
    (hq : ∀ q ∈ qs, 0 ≤ q) :
    ((qs.map Int.toNat).sum : Int) = qs.sum := by
  rw [← sum_natCast_list, map_toNat_natCast_of_nonneg qs hq]

/-- Natural coordinate bounds imply integer coordinate bounds after casting. -/
theorem integer_bounds_of_natural_bounds {ys qs : List Nat}
    (h : BoundaryBounds ys qs) :
    IntegerBoundaryBounds (ys.map (fun n : Nat => (n : Int)))
      (qs.map (fun n : Nat => (n : Int))) := by
  induction h with
  | nil => exact .nil
  | cons hyq _ ih =>
    exact .cons (by dsimp; omega) (by dsimp; omega) ih

/-- The integer allocator reuses the proved natural-number allocator. -/
def fillIntegerBoundaryCounts (qs : List Int) (t : Int) : List Int :=
  (fillBoundaryCounts (qs.map Int.toNat) t.toNat).map (fun n : Nat => (n : Int))

/-- Every allocated integer count respects its original integer capacity. -/
theorem fillIntegerBoundaryCounts_bounded (qs : List Int)
    (hq : ∀ q ∈ qs, 0 ≤ q) (t : Int) :
    IntegerBoundaryBounds (fillIntegerBoundaryCounts qs t) qs := by
  have h := integer_bounds_of_natural_bounds
    (fillBoundaryCounts_bounded (qs.map Int.toNat) t.toNat)
  rw [map_toNat_natCast_of_nonneg qs hq] at h
  exact h

/-- An in-range integer target is realized exactly by the allocator. -/
theorem sum_fillIntegerBoundaryCounts (qs : List Int)
    (hq : ∀ q ∈ qs, 0 ≤ q) (t : Int)
    (ht0 : 0 ≤ t) (htq : t ≤ qs.sum) :
    (fillIntegerBoundaryCounts qs t).sum = t := by
  have hsum := sum_toNat_natCast_of_nonneg qs hq
  have htn : (t.toNat : Int) = t := Int.toNat_of_nonneg ht0
  have hbound : t.toNat ≤ (qs.map Int.toNat).sum := by omega
  unfold fillIntegerBoundaryCounts
  rw [sum_natCast_list, sum_fillBoundaryCounts, Nat.min_eq_left hbound, htn]

/-- Bounded nonnegative integer coordinates have a total in the capacity interval. -/
theorem integer_bounds_sum_interval {ys qs : List Int}
    (h : IntegerBoundaryBounds ys qs) :
    0 ≤ ys.sum ∧ ys.sum ≤ qs.sum := by
  induction h with
  | nil => simp
  | cons hy0 hyq _ ih =>
    simp only [List.sum_cons]
    omega

/-- Every integer in the total-capacity interval, and only those integers,
is an attainable bounded coordinate sum. -/
theorem integer_boundary_count_realizable_iff (qs : List Int)
    (hq : ∀ q ∈ qs, 0 ≤ q) (t : Int) :
    (0 ≤ t ∧ t ≤ qs.sum) ↔
      ∃ ys : List Int, IntegerBoundaryBounds ys qs ∧ ys.sum = t := by
  constructor
  · intro ht
    exact ⟨fillIntegerBoundaryCounts qs t,
      fillIntegerBoundaryCounts_bounded qs hq t,
      sum_fillIntegerBoundaryCounts qs hq t ht.1 ht.2⟩
  · rintro ⟨ys, hb, hs⟩
    have h := integer_bounds_sum_interval hb
    simpa only [hs] using h

/-- The manuscript's positive-integer interval-sum statement, expressed
pointwise as membership in the attainable-sum set. -/
theorem integer_interval_sum_of_positive (qs : List Int)
    (hq : ∀ q ∈ qs, 0 < q) (t : Int) :
    (∃ ys : List Int, IntegerBoundaryBounds ys qs ∧ ys.sum = t) ↔
      0 ≤ t ∧ t ≤ qs.sum := by
  have hnonneg : ∀ q ∈ qs, 0 ≤ q := by
    intro q hmem
    have hpos := hq q hmem
    omega
  exact (integer_boundary_count_realizable_iff qs hnonneg t).symm

end Paper2
