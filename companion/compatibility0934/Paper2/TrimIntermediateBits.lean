import Paper2.TrimPreprocessingCost
import Paper2.CompactInputBitBound
import Paper2.ConstructionArithmeticBounds

/-!
Universal bounds for every prefix of the new preprocessing passes. Rank and
decoder cells, survivor counters and vertex indices stay at most n. Materialized
clipped capacities stay at most Q. The original capacity read before taking a
minimum is bounded by its own encoded length; no active hypothesis is imposed
on the original input. Existing degree-cache prefix/addition bounds cover the
only graph-weight additions. Ghost cost-counter arithmetic is excluded.
-/

namespace Paper2

theorem assigned_ranks_bounded {n : Nat} (vs : List (Fin n)) (k B : Nat)
    (table : Vector Nat n) (hk : k+vs.length≤B) (ht : ∀ v : Fin n, degreeRead table v≤B) :
    ∀ v : Fin n, degreeRead (assignVertexRanks vs k table) v≤B := by
  induction vs generalizing k table with
  | nil => exact ht
  | cons u vs ih =>
    have hk' : (k+1)+vs.length≤B := by simp only [List.length_cons] at hk; omega
    apply ih (k+1) (table.set u.val k) hk'
    intro v
    have h := ht v
    change (table.set u.val k)[v.val]≤B
    rw [Vector.getElem_set]
    split
    · simp only [List.length_cons] at hk
      omega
    · exact h

theorem sequential_values_bounded {n : Nat} (value : Fin n → Nat) (vs : List (Fin n))
    (k B : Nat) (table : Vector Nat n) (hx : ∀ v ∈ vs, value v≤B)
    (ht : ∀ v : Fin n, degreeRead table v≤B) :
    ∀ v : Fin n, degreeRead (assignSequentialValues value vs k table) v≤B := by
  induction vs generalizing k table with
  | nil => exact ht
  | cons u vs ih =>
    have hu := hx u (by simp)
    apply ih (k+1) (table.setIfInBounds k (value u)) (fun v hv => hx v (by simp [hv]))
    intro v
    have h := ht v
    change (table.setIfInBounds k (value u))[v.val]≤B
    rw [Vector.getElem_setIfInBounds]
    split
    · exact hu
    · exact h

theorem survivor_counter_bounded {n : Nat} (degrees : Vector Nat n) (vs : List (Fin n)) :
    (cachedSurvivors degrees vs).1≤vs.length := by
  rw [cached_survivors_count,cached_survivors_list]
  exact List.length_filter_le _ _

theorem clipped_cached_value_le_total {n : Nat} (G : CompactInstance n) (v : Fin n) :
    min (G.capacity v) (degreeRead (degreeVector G) v)≤totalMultiplicity G.support := by
  rw [degree_vector_correct]
  exact Nat.le_trans (Nat.min_le_right _ _) (degree_cache_vertex_degree_le_total G.support v)

theorem trim_survivor_prefix_length {n : Nat} (G : CompactInstance n)
    (processed suffix : List (Fin n)) (h : nonisolatedVertices G.support=processed++suffix) :
    processed.length≤n := by
  have hb := trim_count_le G.support
  unfold trimCount at hb
  rw [h,List.length_append] at hb
  omega

/-- Every state after an arbitrary prefix of the rank pass satisfies the same
bound, including untouched cells initialized to zero. -/
theorem trim_rank_prefix_bound {n : Nat} (G : CompactInstance n)
    (processed suffix : List (Fin n)) (h : nonisolatedVertices G.support=processed++suffix)
    (v : Fin n) :
    degreeRead (assignVertexRanks processed 0 (Vector.replicate n 0)) v≤n := by
  apply assigned_ranks_bounded processed 0 n _
  · simpa using trim_survivor_prefix_length G processed suffix h
  · intro w
    simp [degreeRead]

theorem trim_capacity_prefix_bound {n : Nat} (G : CompactInstance n)
    (processed : List (Fin n)) (v : Fin n) :
    degreeRead (assignSequentialValues
      (fun u => min (G.capacity u) (degreeRead (degreeVector G) u))
      processed 0 (Vector.replicate n 0)) v≤totalMultiplicity G.support := by
  apply sequential_values_bounded _ processed 0 _ _
  · intro u _
    exact clipped_cached_value_le_total G u
  · intro w
    simp [degreeRead]

theorem trim_decode_prefix_bound {n : Nat} (processed : List (Fin n)) (v : Fin n) :
    degreeRead (assignSequentialValues Fin.val processed 0 (Vector.replicate n 0)) v≤n := by
  apply sequential_values_bounded Fin.val processed 0 n _
  · intro u _
    exact Nat.le_of_lt u.isLt
  · intro w
    simp [degreeRead]

/-- Every cell of all three completed indexed tables obeys the bound. Unused
capacity/decoder cells above the new vertex count are covered as well. -/
theorem trim_cache_all_cell_bounds {n : Nat} (G : CompactInstance n) (v : Fin n) :
    degreeRead (trimCacheData G).ranks v≤n ∧
    degreeRead (trimCacheData G).capacities v≤totalMultiplicity G.support ∧
    degreeRead (trimCacheData G).decode v≤n := by
  change degreeRead (assignVertexRanks _ 0 _) v≤n ∧
    degreeRead (assignSequentialValues _ _ 0 _) v≤_ ∧
    degreeRead (assignSequentialValues _ _ 0 _) v≤n
  rw [cached_survivors_correct]
  exact ⟨trim_rank_prefix_bound G (nonisolatedVertices G.support) [] (by simp) v,
    trim_capacity_prefix_bound G _ v,trim_decode_prefix_bound _ v⟩

private theorem nat_member_le_sum (xs : List Nat) (z : Nat) (hz : z ∈ xs) : z≤xs.sum := by
  induction xs with
  | nil => simp at hz
  | cons a xs ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · simp
    · have h := ih hz
      simp only [List.sum_cons]
      omega

/-- Unlike clipped capacities, an original capacity can exceed Q. Its actual
binary length is present in the input measure and is charged here. -/
theorem original_capacity_magnitude_bits {n : Nat} (G : CompactInstance n) (v : Fin n) :
    magnitudeBitLength (G.capacity v : Int)≤capacityInputBits G := by
  change (G.capacity v).log2+1≤((List.finRange n).map (fun w => (G.capacity w).log2+1)).sum
  exact nat_member_le_sum _ _ (List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩)

theorem trim_preprocessing_number_bits {n : Nat} (G : CompactInstance n) (z : Nat)
    (hz : z≤n ∨ z≤2*totalMultiplicity G.support ∨ ∃ v, z=G.capacity v) :
    signedBitLength (z : Int)≤compactInputSize G+3 := by
  rcases hz with hi | hq | ⟨v,rfl⟩
  · have hn := compact_input_dominates_dimension G
    have hl := Nat.log2_le_self z
    unfold incidenceDimension at hn
    simp only [signedBitLength,magnitudeBitLength,Int.natAbs_natCast]
    omega
  · have hp := twice_total_multiplicity_input_power G.support
    have hb := signed_bits_of_natAbs_power_bound (z : Int) (multiplicityInputBits G.support+1)
      (by simpa only [Int.natAbs_natCast] using Nat.le_trans hq hp)
    have hi := compact_input_dominates_multiplicity_bits G
    omega
  · have hf := original_capacity_magnitude_bits G v
    unfold compactInputSize signedBitLength
    omega

/-- The two operands inspected by each minimum, and its result, have explicit
polynomial input-length bounds before any clipping assumption is available. -/
theorem cached_clip_primitive_bits {n : Nat} (G : CompactInstance n) (v : Fin n) :
    signedBitLength (G.capacity v : Int)≤compactInputSize G+3 ∧
    signedBitLength (degreeRead (degreeVector G) v : Int)≤compactInputSize G+3 ∧
    signedBitLength ((min (G.capacity v) (degreeRead (degreeVector G) v) : Nat) : Int)
      ≤compactInputSize G+3 := by
  have hd := degree_vector_bound G v
  have hc := clipped_cached_value_le_total G v
  exact ⟨trim_preprocessing_number_bits G _ (Or.inr (Or.inr ⟨v,rfl⟩)),
    trim_preprocessing_number_bits G _ (Or.inr (Or.inl (by omega))),
    trim_preprocessing_number_bits G _ (Or.inr (Or.inl (by omega)))⟩

/-- Uniform bit bounds at every prefix state of all three new array passes.
The rank counter is precisely the number of processed surviving vertices. -/
theorem trim_preprocessing_prefix_bits {n : Nat} (G : CompactInstance n)
    (processed suffix : List (Fin n)) (h : nonisolatedVertices G.support=processed++suffix)
    (v : Fin n) :
    signedBitLength (processed.length : Int)≤compactInputSize G+3 ∧
    signedBitLength (degreeRead (assignVertexRanks processed 0 (Vector.replicate n 0)) v : Int)
      ≤compactInputSize G+3 ∧
    signedBitLength (degreeRead (assignSequentialValues
      (fun u => min (G.capacity u) (degreeRead (degreeVector G) u))
      processed 0 (Vector.replicate n 0)) v : Int)≤compactInputSize G+3 ∧
    signedBitLength (degreeRead
      (assignSequentialValues Fin.val processed 0 (Vector.replicate n 0)) v : Int)
      ≤compactInputSize G+3 := by
  have hc := trim_capacity_prefix_bound G processed v
  exact ⟨trim_preprocessing_number_bits G _ (Or.inl (trim_survivor_prefix_length G processed suffix h)),
    trim_preprocessing_number_bits G _ (Or.inl (trim_rank_prefix_bound G processed suffix h v)),
    trim_preprocessing_number_bits G _ (Or.inr (Or.inl (by omega))),
    trim_preprocessing_number_bits G _ (Or.inl (trim_decode_prefix_bound processed v))⟩

/-- The only graph-weight additions during preprocessing are the two endpoint
updates of the established degree pass. The first intermediate is included. -/
theorem trim_degree_prefix_bits {n : Nat} (G : CompactInstance n)
    (processed suffix : List (SupportEdge n)) (e : SupportEdge n)
    (h : G.support=processed++e::suffix) (v : Fin n) :
    signedBitLength (degreeRead (accumulateDegrees processed (Vector.replicate n 0)) v : Int)
      ≤compactInputSize G+3 ∧
    signedBitLength (degreeRead
      (degreeAdd (accumulateDegrees processed (Vector.replicate n 0)) e.u e.multiplicity) v : Int)
      ≤compactInputSize G+3 := by
  have hp := degree_prefix_bound G.support processed (e::suffix) h v
  have ha := degree_first_add_intermediate_bound processed suffix e v
  rw [← h] at ha
  exact ⟨trim_preprocessing_number_bits G _ (Or.inr (Or.inl (by omega))),
    trim_preprocessing_number_bits G _ (Or.inr (Or.inl ha))⟩

end Paper2
