import Paper2.FractionalColoring
import Paper2.DegreeCache

/-!
Capacity clipping preserves the actual family of expanded-copy f-matchings.
The temporary clipped capacity may be zero at an isolated vertex; deleting
those vertices is handled by the subsequent explicit reindexing module.
Nothing in this proof identifies the index with a density formula.
-/

namespace Paper2

def clipCapacity {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) : Fin n → Nat :=
  fun v => min (f v) (vertexDegree es v)

theorem clipped_capacity_le_original {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (v : Fin n) : clipCapacity es f v ≤ f v := Nat.min_le_left _ _

theorem clipped_capacity_le_degree {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (v : Fin n) : clipCapacity es f v ≤ vertexDegree es v :=
  Nat.min_le_right _ _

theorem clipped_capacity_positive {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (v : Fin n) (hf : 0 < f v) (hd : 0 < vertexDegree es v) :
    0 < clipCapacity es f v := by
  unfold clipCapacity
  omega

theorem is_f_matching_clip_iff {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (M : GraphCopySelection es) :
    IsFMatching es f M ↔ IsFMatching es (clipCapacity es f) M := by
  constructor
  · intro h v
    exact Nat.le_min.mpr ⟨h v,selected_copy_degree_le es M v⟩
  · intro h v
    exact Nat.le_trans (h v) (clipped_capacity_le_original es f v)

theorem fractional_coloring_clip_iff {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (w : FractionalColoringWeights es) :
    IsFractionalColoring es f w ↔ IsFractionalColoring es (clipCapacity es f) w :=
  fractional_coloring_family_congr es f (clipCapacity es f) (is_f_matching_clip_iff es f) w

theorem fractional_index_clip_iff {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (t : Rat) :
    IsFractionalIndex es f t ↔ IsFractionalIndex es (clipCapacity es f) t :=
  fractional_index_family_congr es f (clipCapacity es f) (is_f_matching_clip_iff es f) t

theorem isolated_selected_degree_zero {n : Nat} (es : List (SupportEdge n))
    (M : GraphCopySelection es) (v : Fin n) (hv : vertexDegree es v = 0) :
    selectedCopyDegree es M v = 0 := by
  have h := selected_copy_degree_le es M v
  omega

/-- Arbitrary changes to isolated-vertex capacities leave every matching and
every fractional covering program unchanged. -/
theorem matching_capacity_congr_on_nonisolates {n : Nat} (es : List (SupportEdge n))
    (f g : Fin n → Nat) (h : ∀ v, 0 < vertexDegree es v → f v = g v)
    (M : GraphCopySelection es) : IsFMatching es f M ↔ IsFMatching es g M := by
  constructor <;> intro hm v
  · by_cases hv : 0 < vertexDegree es v
    · rw [← h v hv]; exact hm v
    · have hz : vertexDegree es v = 0 := by omega
      rw [isolated_selected_degree_zero es M v hz]
      exact Nat.zero_le _
  · by_cases hv : 0 < vertexDegree es v
    · rw [h v hv]; exact hm v
    · have hz : vertexDegree es v = 0 := by omega
      rw [isolated_selected_degree_zero es M v hz]
      exact Nat.zero_le _

theorem fractional_index_congr_on_nonisolates {n : Nat} (es : List (SupportEdge n))
    (f g : Fin n → Nat) (h : ∀ v, 0 < vertexDegree es v → f v = g v) (t : Rat) :
    IsFractionalIndex es f t ↔ IsFractionalIndex es g t :=
  fractional_index_family_congr es f g (matching_capacity_congr_on_nonisolates es f g h) t

end Paper2
