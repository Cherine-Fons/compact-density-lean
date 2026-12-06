import Paper2.IsolateRemoval
import Paper2.ColoringRelabeling

/-!
Clipping plus actual isolate deletion preserves the genuine fractional covering
program, including its attained optimum. The copy bijection retains every
support-record position and every local copy index. This theorem is independent
of the still-separate characterization of that optimum by degree and density.
-/

namespace Paper2

private def trimRelabelingFrom {n : Nat} (es : List (SupportEdge n)) :
    (xs : List (SupportEdge n)) → (h : ∀ e ∈ xs, e ∈ es) →
      SupportRelabeling (trimDecode es) xs
        (xs.attach.map (fun e => trimEdge es e.val (h e.val e.property)))
  | [], _ => .nil
  | e::xs, h => by
      have hh : e ∈ es := h e (by simp)
      have ht : ∀ d ∈ xs, d ∈ es := fun d hd => h d (by simp [hd])
      have R : SupportRelabeling (trimDecode es) (e::xs)
          (trimEdge es e hh :: xs.attach.map (fun d => trimEdge es d.val (ht d.val d.property))) :=
        .cons rfl
          (trim_decode_encode es e.u (edge_endpoint_degree_positive es e hh e.u (Or.inl rfl)))
          (trim_decode_encode es e.v (edge_endpoint_degree_positive es e hh e.v (Or.inr rfl)))
          (trimRelabelingFrom es xs ht)
      simpa only [List.attach_cons,List.map_cons,List.map_map,Function.comp_def] using R

def trimRelabeling {n : Nat} (es : List (SupportEdge n)) :
    SupportRelabeling (trimDecode es) es (trimSupport es) :=
  trimRelabelingFrom es es (fun _ h => h)

theorem trim_decode_covers_nonisolates {n : Nat} (es : List (SupportEdge n))
    (v : Fin n) (hv : 0 < vertexDegree es v) : ∃ i, trimDecode es i=v :=
  ⟨trimEncode es v hv,trim_decode_encode es v hv⟩

/-- This is equality of the entire rational covering feasible sets, under an
explicit bijection on copies and matching selections. -/
theorem clipped_trimmed_coloring_iff {n : Nat} (G : CompactInstance n)
    (w : FractionalColoringWeights G.support) :
    IsFractionalColoring G.support G.capacity w ↔
      IsFractionalColoring (clippedTrimmedInstance G).support (clippedTrimmedInstance G).capacity
        ((trimRelabeling G.support).weights w) :=
  (fractional_coloring_clip_iff G.support G.capacity w).trans
    ((trimRelabeling G.support).coloring_iff (trim_decode_injective G.support)
      (trim_decode_covers_nonisolates G.support) (clipCapacity G.support G.capacity) w)

/-- The actual fractional index is invariant under clipping and deletion of
isolates. This does not use a proposed degree/density formula for the index. -/
theorem clipped_trimmed_index_iff {n : Nat} (G : CompactInstance n) (t : Rat) :
    IsFractionalIndex G.support G.capacity t ↔
      IsFractionalIndex (clippedTrimmedInstance G).support (clippedTrimmedInstance G).capacity t :=
  (fractional_index_clip_iff G.support G.capacity t).trans
    ((trimRelabeling G.support).index_iff (trim_decode_injective G.support)
      (trim_decode_covers_nonisolates G.support) (clipCapacity G.support G.capacity) t)

theorem clipped_trimmed_coloring_total {n : Nat} (G : CompactInstance n)
    (w : FractionalColoringWeights G.support) :
    coloringTotal ((trimRelabeling G.support).weights w)=coloringTotal w :=
  (trimRelabeling G.support).total_weights w

/-- General compact input permits an empty support and isolated vertices. -/
structure CapacityInput (n : Nat) where
  support : List (SupportEdge n)
  support_simple : (support.map fun e => (e.u,e.v)).Nodup
  capacity : Fin n → Nat
  capacity_pos : ∀ v, 0 < capacity v

def CapacityInput.toCompact {n : Nat} (G : CapacityInput n) (hne : G.support ≠ []) :
    CompactInstance n :=
  ⟨G.support,hne,G.support_simple,G.capacity,G.capacity_pos⟩

structure ActiveCapacityInput where
  vertexCount : Nat
  graph : CompactInstance vertexCount
  active : Active graph

/-- The empty branch is an explicit result; every nonempty branch is an actual
canonical compact instance with positive active capacities. -/
def prepareCapacityInput {n : Nat} (G : CapacityInput n) : Option ActiveCapacityInput :=
  if h : G.support=[] then none
  else some ⟨trimCount G.support,clippedTrimmedInstance (G.toCompact h),
    clipped_trimmed_active (G.toCompact h)⟩

theorem prepare_capacity_input_empty_iff {n : Nat} (G : CapacityInput n) :
    prepareCapacityInput G=none ↔ G.support=[] := by
  unfold prepareCapacityInput
  split <;> simp_all

theorem capacity_input_empty_index {n : Nat} (G : CapacityInput n) (h : G.support=[]) :
    IsFractionalIndex G.support G.capacity 0 := by
  rw [h]
  exact empty_support_fractional_index G.capacity

theorem prepared_capacity_input_index {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (h : prepareCapacityInput G=some P) (t : Rat) :
    IsFractionalIndex G.support G.capacity t ↔ IsFractionalIndex P.graph.support P.graph.capacity t := by
  unfold prepareCapacityInput at h
  split at h
  · simp at h
  · rename_i hne
    have he := Option.some.inj h
    cases he
    exact clipped_trimmed_index_iff (G.toCompact hne) t

theorem prepared_capacity_input_dimensions {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (h : prepareCapacityInput G=some P) :
    P.vertexCount ≤ n ∧ P.graph.support.length=G.support.length := by
  unfold prepareCapacityInput at h
  split at h
  · simp at h
  · rename_i hne
    have he := Option.some.inj h
    cases he
    exact ⟨trim_count_le G.support,trim_support_length G.support⟩

end Paper2
