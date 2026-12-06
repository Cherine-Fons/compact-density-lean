import Paper2.AggregationSortCost
import Paper2.AggregationDensity

/-!
Literal counted support preprocessing. A lexicographic endpoint comparator
is charged at most three scalar comparisons; equality of endpoint pairs is
charged two, and orienting a raw record is charged one. The addition counter
counts additions of multiplicities. List construction, traversal and pointer
bookkeeping are not integer arithmetic in this comparison/summation model.
This is the optional preprocessing paragraph after `lem:aggregation`; it is
not inserted into the canonical-input main solver's operation bound.
-/

namespace Paper2.Aggregation

structure AggregationResult (n : Nat) where
  value : List (SupportEdge n)
  comparisons : Nat
  additions : Nat

def coalesceCounted {n : Nat} : List (SupportEdge n) → AggregationResult n
  | [] => ⟨[], 0, 0⟩
  | e :: es =>
    let tail := coalesceCounted es
    match tail.value with
    | [] => ⟨[e], tail.comparisons, tail.additions⟩
    | f :: fs =>
      if ends e = ends f then
        ⟨addParallel e f :: fs, tail.comparisons + 2, tail.additions + 1⟩
      else
        ⟨e :: f :: fs, tail.comparisons + 2, tail.additions⟩

theorem coalesce_counted_refines {n : Nat} (es : List (SupportEdge n)) :
    (coalesceCounted es).value = coalesce es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [coalesceCounted, coalesce]
    split
    · rename_i ht
      rw [← ih, ht]
      rfl
    · rename_i f fs ht
      rw [← ih, ht]
      simp only [prependMerged]
      split <;> rfl

theorem coalesce_comparison_bound {n : Nat} (es : List (SupportEdge n)) :
    (coalesceCounted es).comparisons ≤ 2 * es.length := by
  induction es with
  | nil => simp [coalesceCounted]
  | cons e es ih =>
    simp only [coalesceCounted]
    split
    · simp only; simp only [List.length_cons]; omega
    · split <;> simp only <;> simp only [List.length_cons] <;> omega

/-- Every multiplicity addition deletes exactly one support record. -/
theorem coalesce_additions_exact {n : Nat} (es : List (SupportEdge n)) :
    (coalesceCounted es).additions + (coalesceCounted es).value.length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [coalesceCounted]
    split
    · rename_i ht
      rw [ht] at ih
      simp only [List.length_cons, List.length_nil] at *
      omega
    · rename_i f fs ht
      rw [ht] at ih
      split <;> simp only [List.length_cons] at * <;> omega

def aggregateCounted {n : Nat} (es : List (RawEdge n)) : AggregationResult n :=
  let oriented := es.map orient
  let sorted := countedSort endpointLEB oriented
  let result := coalesceCounted sorted.value
  ⟨result.value, es.length + 3 * sorted.comparisons + result.comparisons, result.additions⟩

theorem aggregate_counted_refines {n : Nat} (es : List (RawEdge n)) :
    (aggregateCounted es).value = aggregate es := by
  simp only [aggregateCounted, coalesce_counted_refines, counted_sort_refines, aggregate]

theorem aggregate_additions_exact {n : Nat} (es : List (RawEdge n)) :
    (aggregateCounted es).additions + (aggregate es).length = es.length := by
  have hh := coalesce_additions_exact (countedSort endpointLEB (es.map orient)).value
  simpa only [aggregateCounted, coalesce_counted_refines, counted_sort_refines,
    List.length_mergeSort, List.length_map, aggregate] using hh

theorem aggregate_addition_bound {n : Nat} (es : List (RawEdge n)) :
    (aggregateCounted es).additions ≤ es.length := by
  have hh := aggregate_additions_exact es
  omega

theorem aggregate_support_length_bound {n : Nat} (es : List (RawEdge n)) :
    (aggregate es).length ≤ es.length := by
  have hh := aggregate_additions_exact es
  omega

theorem aggregate_comparison_bound {n : Nat} (es : List (RawEdge n)) :
    (aggregateCounted es).comparisons ≤ 6 * es.length * (es.length.log2 + 1) := by
  have hs := counted_sort_comparisons endpointLEB (es.map orient)
  have hc := coalesce_comparison_bound (countedSort endpointLEB (es.map orient)).value
  simp only [List.length_map] at hs
  rw [counted_sort_refines, List.length_mergeSort, List.length_map] at hc
  unfold aggregateCounted
  simp only
  rw [counted_sort_refines]
  have hp : es.length ≤ es.length * (es.length.log2+1) := by
    have h := Nat.mul_le_mul_left es.length (show 1 ≤ es.length.log2+1 by omega)
    simpa only [Nat.mul_one] using h
  grind

/-- The displayed O(r log(r+1)) comparison rate, with an explicit constant. -/
theorem aggregate_preprocessing_rate {n : Nat} (es : List (RawEdge n))
    (hne : es ≠ []) :
    (aggregateCounted es).comparisons ≤ 12 * es.length * (es.length+1).log2 ∧
    (aggregateCounted es).additions ≤ es.length := by
  refine ⟨?_, aggregate_addition_bound es⟩
  have hr : 0 < es.length := by cases es <;> simp_all
  have hlog : es.length.log2 ≤ (es.length+1).log2 := by
    apply (Nat.le_log2 (by omega : es.length+1 ≠ 0)).mpr
    exact Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)
  have hpos : 1 ≤ (es.length+1).log2 := by
    apply (Nat.le_log2 (by omega : es.length+1 ≠ 0)).mpr
    simp only [Nat.pow_one]
    omega
  have hb := aggregate_comparison_bound es
  have hm := Nat.mul_le_mul_left (6*es.length)
    (show es.length.log2+1 ≤ 2*(es.length+1).log2 by omega)
  grind

end Paper2.Aggregation
