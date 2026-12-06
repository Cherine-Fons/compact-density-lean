import Paper2Math.RadialCopyBridge

/-!
The complete radial membership equivalence, for every positive real t and
arbitrary positive original vertex capacities. The reverse direction uses the
already constructed exact optimal cover, pads it by the empty matching, and
normalizes. There is no clipping assertion about the standalone density.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math.Radial
open Paper2

def actualMatchingVector {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (M : ActualMatching es f) : GraphCopy es → ℝ := fun c => if M.val c then 1 else 0

theorem matching_vertices_range {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) :
    matchingVertices es f = Set.range (actualMatchingVector es f) := by
  ext x
  constructor
  · rintro ⟨M, hM, rfl⟩; exact ⟨⟨M,hM⟩, rfl⟩
  · rintro ⟨M,rfl⟩; exact ⟨M.val, M.property, rfl⟩

theorem matching_convex_hull_iff_mixture {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (x : GraphCopy es → ℝ) :
    x ∈ convexHull ℝ (matchingVertices es f) ↔ InRealMatchingConvexHull es f x := by
  classical
  constructor
  · intro hx
    rw [matching_vertices_range] at hx
    obtain ⟨p, hp0, hp1, hmarg⟩ := finite_convex_hull_law (actualMatchingVector es f) x hx
    refine ⟨canonicalColoringToList p, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨M, _, rfl⟩ := List.mem_map.mp hq
      exact ⟨hp0 M, M.property⟩
    · rw [canonical_to_list_total]
      exact hp1
    · intro c
      rw [canonical_to_list_coverage]
      simpa [canonicalCopyCoverage, actualMatchingVector, mul_ite] using hmarg c
  · rintro ⟨w, hw⟩
    let p := realColoringToCanonical f w
    have hp0 := real_to_canonical_nonnegative es f w (fun q hq => (hw.1 q hq).1)
    have hp1 : (∑ M, p M) = 1 :=
      (real_to_canonical_total es f w (fun q hq => (hw.1 q hq).2)).trans hw.2.1
    apply mem_convexHull_of_exists_fintype p (actualMatchingVector es f) hp0 hp1
    · intro M; exact ⟨M.val, M.property, rfl⟩
    · ext c
      have hc := real_to_canonical_coverage es f w (fun q hq => (hw.1 q hq).2) c
      rw [hw.2.2 c] at hc
      simpa [p, actualMatchingVector, canonicalCopyCoverage, mul_ite] using hc

theorem empty_selection_matching {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) :
    IsFMatching es f (fun _ => false) := by
  intro v
  simp [selectedCopyDegree, copySetSize]

def addEmptyWeight {n : Nat} {es : List (SupportEdge n)}
    (a : ℝ) (w : RealFractionalColoringWeights es) : RealFractionalColoringWeights es :=
  ((fun _ => false), a) :: w

theorem total_add_empty {n : Nat} (es : List (SupportEdge n))
    (a : ℝ) (w : RealFractionalColoringWeights es) :
    realColoringTotal (addEmptyWeight a w) = a + realColoringTotal w := rfl

theorem coverage_add_empty {n : Nat} (es : List (SupportEdge n))
    (a : ℝ) (w : RealFractionalColoringWeights es) (c : GraphCopy es) :
    realCopyCoverage es (addEmptyWeight a w) c = realCopyCoverage es w c := by
  simp [addEmptyWeight, realCopyCoverage]

/-- Empty-matching padding retains exact per-copy coverage and makes the total
exactly t before division by t. -/
theorem exact_cover_padded_mixture {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : RealFractionalColoringWeights es) (hw : IsRealFractionalColoring es f w)
    (hcov : ∀ c, realCopyCoverage es w c = 1) (t : ℝ) (ht : 0 < t)
    (hle : realColoringTotal w ≤ t) :
    InRealMatchingConvexHull es f (uniformRealCopyVector es t) := by
  let u := addEmptyWeight (t - realColoringTotal w) w
  have hu : ∀ q ∈ u, 0 ≤ q.2 ∧ IsFMatching es f q.1 := by
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      exact ⟨sub_nonneg.mpr hle, empty_selection_matching es f⟩
    · exact hw.1 q hq
  have hut : realColoringTotal u = t := by rw [total_add_empty]; ring
  refine ⟨scaleRealColoringWeights t⁻¹ u, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨mul_nonneg (inv_nonneg.mpr ht.le) (hu p hp).1, (hu p hp).2⟩
  · rw [real_coloring_total_scale, hut, inv_mul_cancel₀ (ne_of_gt ht)]
  · intro c
    rw [real_copy_coverage_scale, coverage_add_empty, hcov, mul_one]
    rfl

def asCapacityInput {n : Nat} (G : CompactInstance n) : CapacityInput n :=
  ⟨G.support, G.support_simple, G.capacity, G.capacity_pos⟩

/-- Every attained real fractional index has an exact-cover optimizer. This is
the previously verified construction, identified by uniqueness of the genuine
covering optimum; no formula for chi is assumed. -/
theorem real_index_has_exact_optimizer {n : Nat} (G : CompactInstance n) (chi : ℝ)
    (hchi : IsRealFractionalIndex G.support G.capacity chi) :
    ∃ w : RealFractionalColoringWeights G.support,
      IsRealFractionalColoring G.support G.capacity w ∧ realColoringTotal w = chi ∧
      ∀ c, realCopyCoverage G.support w c = 1 := by
  obtain ⟨w, hw, htotal, hcov⟩ := general_capacity_index_exact_real_cover (asCapacityInput G)
  have hv := general_capacity_index_solver_is_real_fractional_index (asCapacityInput G)
  have he := real_fractional_index_unique G.support G.capacity _ chi hv hchi
  exact ⟨w, hw, htotal.trans he, hcov⟩

/-- Uniform expanded radial membership is equivalent to being at least the
actual attained fractional index, for every positive real parameter. -/
theorem expanded_radial_index_iff {n : Nat} (G : CompactInstance n) (chi t : ℝ)
    (hchi : IsRealFractionalIndex G.support G.capacity chi) (ht : 0 < t) :
    (fun _ : GraphCopy G.support => t⁻¹) ∈ convexHull ℝ (matchingVertices G.support G.capacity) ↔
      chi ≤ t := by
  rw [matching_convex_hull_iff_mixture]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hc, htotal⟩ := uniform_real_matching_mixture_gives_cover G.support G.capacity t ht w hw
    obtain ⟨_, _, _, hmin⟩ := hchi
    simpa only [htotal] using hmin _ hc
  · intro hle
    obtain ⟨w, hw, htotal, hcov⟩ := real_index_has_exact_optimizer G chi hchi
    exact exact_cover_padded_mixture G.support G.capacity w hw hcov t ht (htotal ▸ hle)

/-- P2-039, complete: both equivalences of Lemma `lem:radial`, with the original
capacities and genuine compact/expanded convex hulls. No Active hypothesis. -/
theorem radial_membership {n : Nat} (G : CompactInstance n) (chi t : ℝ)
    (hchi : IsRealFractionalIndex G.support G.capacity chi) (ht : 0 < t) :
    ((fun e : SupportClass G.support => (e.val.multiplicity : ℝ) / t) ∈
        convexHull ℝ (compactIntegerVertices G.support G.capacity) ↔
      (fun _ : GraphCopy G.support => t⁻¹) ∈ convexHull ℝ (matchingVertices G.support G.capacity)) ∧
    ((fun _ : GraphCopy G.support => t⁻¹) ∈ convexHull ℝ (matchingVertices G.support G.capacity) ↔
      chi ≤ t) :=
  ⟨compact_expanded_radial_membership G t, expanded_radial_index_iff G chi t hchi ht⟩

end Paper2Math.Radial
