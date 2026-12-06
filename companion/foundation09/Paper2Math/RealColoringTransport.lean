import Paper2Math.RealFractionalColoring

/-!
Real-weight transport along the existing explicit copy bijection. The matching
membership proofs are reused unchanged; weights are transported as actual reals.
-/
namespace Paper2

 theorem real_fractional_coloring_family_congr {n : Nat} (es : List (SupportEdge n))
    (f g : Fin n → Nat) (h : ∀ M, IsFMatching es f M ↔ IsFMatching es g M)
    (w : RealFractionalColoringWeights es) :
    IsRealFractionalColoring es f w ↔ IsRealFractionalColoring es g w := by
  constructor
  · rintro ⟨hw, hcover⟩
    exact ⟨fun p hp => ⟨(hw p hp).1, (h p.1).mp (hw p hp).2⟩, hcover⟩
  · rintro ⟨hw, hcover⟩
    exact ⟨fun p hp => ⟨(hw p hp).1, (h p.1).mpr (hw p hp).2⟩, hcover⟩

theorem real_fractional_index_family_congr {n : Nat} (es : List (SupportEdge n))
    (f g : Fin n → Nat) (h : ∀ M, IsFMatching es f M ↔ IsFMatching es g M) (t : ℝ) :
    IsRealFractionalIndex es f t ↔ IsRealFractionalIndex es g t := by
  constructor
  · rintro ⟨w, hw, ht, hmin⟩
    exact ⟨w, (real_fractional_coloring_family_congr es f g h w).mp hw, ht,
      fun w' hw' => hmin w' ((real_fractional_coloring_family_congr es f g h w').mpr hw')⟩
  · rintro ⟨w, hw, ht, hmin⟩
    exact ⟨w, (real_fractional_coloring_family_congr es f g h w).mpr hw, ht,
      fun w' hw' => hmin w' ((real_fractional_coloring_family_congr es f g h w').mp hw')⟩

theorem real_fractional_coloring_clip_iff {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (w : RealFractionalColoringWeights es) :
    IsRealFractionalColoring es f w ↔ IsRealFractionalColoring es (clipCapacity es f) w :=
  real_fractional_coloring_family_congr es f (clipCapacity es f) (is_f_matching_clip_iff es f) w

theorem real_fractional_index_clip_iff {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (t : ℝ) :
    IsRealFractionalIndex es f t ↔ IsRealFractionalIndex es (clipCapacity es f) t :=
  real_fractional_index_family_congr es f (clipCapacity es f) (is_f_matching_clip_iff es f) t

namespace SupportRelabeling
variable {n k : Nat}

def realWeights {decode : Fin k → Fin n} {es fs} (R : SupportRelabeling decode es fs)
    (w : RealFractionalColoringWeights es) : RealFractionalColoringWeights fs :=
  w.map (fun p => (R.selection p.1,p.2))

def realUnweights {decode : Fin k → Fin n} {es fs} (R : SupportRelabeling decode es fs)
    (w : RealFractionalColoringWeights fs) : RealFractionalColoringWeights es :=
  w.map (fun p => (R.unselection p.1,p.2))

theorem real_weights_unweights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : RealFractionalColoringWeights fs) :
    R.realWeights (R.realUnweights w)=w := by
  simp [realWeights,realUnweights,List.map_map,Function.comp_def,selection_unselection]

theorem real_unweights_weights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : RealFractionalColoringWeights es) :
    R.realUnweights (R.realWeights w)=w := by
  simp [realWeights,realUnweights,List.map_map,Function.comp_def,unselection_selection]

theorem real_total_weights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : RealFractionalColoringWeights es) :
    realColoringTotal (R.realWeights w)=realColoringTotal w := by
  simp [realColoringTotal,realWeights,List.map_map,Function.comp_def]

theorem real_total_unweights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : RealFractionalColoringWeights fs) :
    realColoringTotal (R.realUnweights w)=realColoringTotal w := by
  simp [realColoringTotal,realUnweights,List.map_map,Function.comp_def]

theorem real_coverage_weights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : RealFractionalColoringWeights es)
    (c : GraphCopy fs) : realCopyCoverage fs (R.realWeights w) c=realCopyCoverage es w (R.backward c) := by
  simp [realCopyCoverage,realWeights,selection,List.map_map,Function.comp_def]
  rfl

theorem real_coloring_iff {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (hinj : Function.Injective decode)
    (hcover : ∀ v, 0 < vertexDegree es v → ∃ i, decode i=v)
    (f : Fin n → Nat) (w : RealFractionalColoringWeights es) :
    IsRealFractionalColoring es f w ↔ IsRealFractionalColoring fs (fun i => f (decode i)) (R.realWeights w) := by
  constructor
  · rintro ⟨hw,hc⟩
    constructor
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ⟨(hw q hq).1,(R.matching_iff hinj hcover f q.1).mp (hw q hq).2⟩
    · intro c
      rw [R.real_coverage_weights]
      exact hc _
  · rintro ⟨hw,hc⟩
    constructor
    · intro p hp
      have hh := hw (R.selection p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
      exact ⟨hh.1,(R.matching_iff hinj hcover f p.1).mpr hh.2⟩
    · intro c
      have hh := hc (R.forward c)
      rw [R.real_coverage_weights,R.backward_forward] at hh
      exact hh

theorem real_index_iff {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (hinj : Function.Injective decode)
    (hcover : ∀ v, 0 < vertexDegree es v → ∃ i, decode i=v)
    (f : Fin n → Nat) (t : ℝ) :
    IsRealFractionalIndex es f t ↔ IsRealFractionalIndex fs (fun i => f (decode i)) t := by
  constructor
  · rintro ⟨w,hw,ht,hmin⟩
    refine ⟨R.realWeights w,(R.real_coloring_iff hinj hcover f w).mp hw,?_,?_⟩
    · rw [R.real_total_weights]; exact ht
    · intro w' hw'
      have hh : IsRealFractionalColoring es f (R.realUnweights w') :=
        (R.real_coloring_iff hinj hcover f _).mpr (by simpa only [R.real_weights_unweights] using hw')
      have hb := hmin _ hh
      rwa [R.real_total_unweights] at hb
  · rintro ⟨w,hw,ht,hmin⟩
    refine ⟨R.realUnweights w,?_,?_,?_⟩
    · exact (R.real_coloring_iff hinj hcover f _).mpr (by simpa only [R.real_weights_unweights] using hw)
    · rw [R.real_total_unweights]; exact ht
    · intro w' hw'
      have hb := hmin (R.realWeights w') ((R.real_coloring_iff hinj hcover f _).mp hw')
      rwa [R.real_total_weights] at hb

end SupportRelabeling

theorem clipped_trimmed_real_coloring_iff {n : Nat} (G : CompactInstance n)
    (w : RealFractionalColoringWeights G.support) :
    IsRealFractionalColoring G.support G.capacity w ↔
      IsRealFractionalColoring (clippedTrimmedInstance G).support
        (clippedTrimmedInstance G).capacity ((trimRelabeling G.support).realWeights w) :=
  (real_fractional_coloring_clip_iff G.support G.capacity w).trans
    ((trimRelabeling G.support).real_coloring_iff (trim_decode_injective G.support)
      (trim_decode_covers_nonisolates G.support) (clipCapacity G.support G.capacity) w)

theorem clipped_trimmed_real_index_iff {n : Nat} (G : CompactInstance n) (t : ℝ) :
    IsRealFractionalIndex G.support G.capacity t ↔
      IsRealFractionalIndex (clippedTrimmedInstance G).support
        (clippedTrimmedInstance G).capacity t :=
  (real_fractional_index_clip_iff G.support G.capacity t).trans
    ((trimRelabeling G.support).real_index_iff (trim_decode_injective G.support)
      (trim_decode_covers_nonisolates G.support) (clipCapacity G.support G.capacity) t)

theorem prepared_capacity_input_real_index {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (h : prepareCapacityInput G = some P) (t : ℝ) :
    IsRealFractionalIndex G.support G.capacity t ↔
      IsRealFractionalIndex P.graph.support P.graph.capacity t := by
  unfold prepareCapacityInput at h
  split at h
  · simp at h
  · rename_i hne
    have he := Option.some.inj h
    cases he
    exact clipped_trimmed_real_index_iff (G.toCompact hne) t

end Paper2
