import Std

/-!
Constructive count realizability for a finite list of boundary capacities.

This is a natural-number count formulation of the manuscript's interval lemma.
The association of list entries with graph boundary edges is a separate pending
formalization. Zero capacities and the empty list are permitted in this stronger
arithmetic statement.
-/

namespace Paper2

/-- Two lists have the same length and satisfy entrywise capacity bounds. -/
inductive BoundaryBounds : List Nat → List Nat → Prop
  | nil : BoundaryBounds [] []
  | cons {y q : Nat} {ys qs : List Nat} :
      y ≤ q → BoundaryBounds ys qs → BoundaryBounds (y :: ys) (q :: qs)

/-- Greedily allocate the target among capacities, in list order. -/
def fillBoundaryCounts : List Nat → Nat → List Nat
  | [], _ => []
  | q :: qs, t => min q t :: fillBoundaryCounts qs (t - min q t)

/-- Every greedy entry respects its corresponding capacity. -/
theorem fillBoundaryCounts_bounded (qs : List Nat) (t : Nat) :
    BoundaryBounds (fillBoundaryCounts qs t) qs := by
  induction qs generalizing t with
  | nil => exact .nil
  | cons q qs ih =>
    exact .cons (Nat.min_le_left q t) (ih (t - min q t))

/-- Greedy allocation realizes the smaller of the target and total capacity. -/
theorem sum_fillBoundaryCounts (qs : List Nat) (t : Nat) :
    (fillBoundaryCounts qs t).sum = min t qs.sum := by
  induction qs generalizing t with
  | nil => simp [fillBoundaryCounts]
  | cons q qs ih =>
    simp only [fillBoundaryCounts, List.sum_cons, ih]
    omega

/-- Componentwise capacity bounds imply a bound on the total count. -/
theorem sum_le_of_boundary_bounds {ys qs : List Nat}
    (h : BoundaryBounds ys qs) :
    ys.sum ≤ qs.sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hyq _ ih =>
    simpa only [List.sum_cons] using Nat.add_le_add hyq ih

/-- A target can be realized exactly if and only if it is within total capacity. -/
theorem boundary_count_realizable_iff (qs : List Nat) (t : Nat) :
    t ≤ qs.sum ↔
      ∃ ys : List Nat, BoundaryBounds ys qs ∧ ys.sum = t := by
  constructor
  · intro h
    exact ⟨fillBoundaryCounts qs t, fillBoundaryCounts_bounded qs t,
      (sum_fillBoundaryCounts qs t).trans (Nat.min_eq_left h)⟩
  · intro h
    obtain ⟨ys, hbound, hsum⟩ := h
    rw [← hsum]
    exact sum_le_of_boundary_bounds hbound

end Paper2
