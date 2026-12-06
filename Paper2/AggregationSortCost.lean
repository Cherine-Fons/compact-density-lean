import Paper2.AggregationCore
import Init.Data.Nat.Lemmas

/-!
An explicit comparator-counted balanced merge sort, proved equal to the
library mergeSort used by aggregation. The count records comparator calls;
orientation and endpoint equality have separate constant comparison charges.
No comparison or sum depends on expanded edge multiplicity.
-/

namespace Paper2.Aggregation

structure SortedResult (α : Type) where
  value : List α
  comparisons : Nat

def mergeCounted {α : Type} (le : α → α → Bool)
    (xs ys : List α) : SortedResult α :=
  match xs, ys with
  | [], ys => ⟨ys, 0⟩
  | xs, [] => ⟨xs, 0⟩
  | x :: xs, y :: ys =>
    if le x y then
      let t := mergeCounted le xs (y :: ys)
      ⟨x :: t.value, t.comparisons + 1⟩
    else
      let t := mergeCounted le (x :: xs) ys
      ⟨y :: t.value, t.comparisons + 1⟩

theorem merge_counted_refines {α : Type} (le : α → α → Bool) (xs ys : List α) :
    (mergeCounted le xs ys).value = List.merge xs ys le := by
  induction xs generalizing ys with
  | nil => simp [mergeCounted]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeCounted]
    | cons y ys ihy =>
      simp only [mergeCounted, List.merge]
      split
      · exact congrArg (List.cons x) (ih (y :: ys))
      · exact congrArg (List.cons y) ihy

theorem merge_counted_comparisons {α : Type} (le : α → α → Bool) (xs ys : List α) :
    (mergeCounted le xs ys).comparisons ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeCounted]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeCounted]
    | cons y ys ihy =>
      have hh := ih (y :: ys)
      simp only [mergeCounted]
      split <;> simp only <;> simp only [List.length_cons] at * <;> omega

def sortFuel {α : Type} (le : α → α → Bool) : Nat → List α → SortedResult α
  | 0, xs => ⟨xs, 0⟩
  | _ + 1, [] => ⟨[], 0⟩
  | _ + 1, [x] => ⟨[x], 0⟩
  | k + 1, x :: y :: xs =>
    let all := x :: y :: xs
    let p := (all.length + 1) / 2
    let left := sortFuel le k (all.take p)
    let right := sortFuel le k (all.drop p)
    let result := mergeCounted le left.value right.value
    ⟨result.value, left.comparisons + right.comparisons + result.comparisons⟩

theorem sort_fuel_length {α : Type} (le : α → α → Bool) (k : Nat) (xs : List α) :
    (sortFuel le k xs).value.length = xs.length := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y xs =>
        simp only [sortFuel, merge_counted_refines, List.length_merge, ih,
          List.length_take, List.length_drop]
        omega

theorem sort_fuel_comparisons {α : Type} (le : α → α → Bool) (k : Nat) (xs : List α) :
    (sortFuel le k xs).comparisons ≤ k * xs.length := by
  induction k generalizing xs with
  | zero => simp [sortFuel]
  | succ k ih =>
    cases xs with
    | nil => simp [sortFuel]
    | cons x xs =>
      cases xs with
      | nil => simp [sortFuel]
      | cons y xs =>
        let all := x :: y :: xs
        let p := (all.length + 1) / 2
        have hl := ih (all.take p)
        have hr := ih (all.drop p)
        have hm := merge_counted_comparisons le
          (sortFuel le k (all.take p)).value (sortFuel le k (all.drop p)).value
        rw [sort_fuel_length, sort_fuel_length] at hm
        have hlen : (all.take p).length + (all.drop p).length = all.length := by simp; omega
        change (sortFuel le k (all.take p)).comparisons +
          (sortFuel le k (all.drop p)).comparisons +
          (mergeCounted le (sortFuel le k (all.take p)).value
            (sortFuel le k (all.drop p)).value).comparisons ≤ (k+1) * all.length
        have hd : k * (all.take p).length + k * (all.drop p).length = k * all.length := by
          rw [← Nat.mul_add, hlen]
        rw [Nat.add_mul, Nat.one_mul]
        omega

theorem sort_fuel_refines {α : Type} (le : α → α → Bool) (k : Nat) (xs : List α)
    (hsize : xs.length ≤ 2^k) :
    (sortFuel le k xs).value = xs.mergeSort le := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sortFuel]
    | cons x xs =>
      cases xs with
      | nil => simp [sortFuel]
      | cons y xs => simp at hsize
  | succ k ih =>
    cases xs with
    | nil => simp [sortFuel]
    | cons x xs =>
      cases xs with
      | nil => simp [sortFuel]
      | cons y xs =>
        let all := x :: y :: xs
        let p := (all.length + 1) / 2
        have hl : (all.take p).length ≤ 2^k := by
          simp only [List.length_take]
          simp only [Nat.pow_succ, List.length_cons] at hsize
          dsimp [p, all]
          omega
        have hr : (all.drop p).length ≤ 2^k := by
          simp only [List.length_drop]
          simp only [Nat.pow_succ, List.length_cons] at hsize
          dsimp [p, all]
          omega
        change (mergeCounted le (sortFuel le k (all.take p)).value
          (sortFuel le k (all.drop p)).value).value = all.mergeSort le
        rw [merge_counted_refines, ih _ hl, ih _ hr]
        have he := List.mergeSort_append (le := le) (all.take p) (all.drop p)
          (by simp only [List.length_take, List.length_drop]; dsimp [p]; omega)
          (by simp only [List.length_take, List.length_drop]; dsimp [p]; omega)
        simpa only [List.take_append_drop] using he.symm

def countedSort {α : Type} (le : α → α → Bool) (xs : List α) : SortedResult α :=
  sortFuel le (xs.length.log2 + 1) xs

theorem counted_sort_refines {α : Type} (le : α → α → Bool) (xs : List α) :
    (countedSort le xs).value = xs.mergeSort le :=
  sort_fuel_refines le _ xs (Nat.le_of_lt Nat.lt_log2_self)

theorem counted_sort_comparisons {α : Type} (le : α → α → Bool) (xs : List α) :
    (countedSort le xs).comparisons ≤ xs.length * (xs.length.log2 + 1) := by
  simpa only [countedSort, Nat.mul_comm] using sort_fuel_comparisons le (xs.length.log2+1) xs

end Paper2.Aggregation
