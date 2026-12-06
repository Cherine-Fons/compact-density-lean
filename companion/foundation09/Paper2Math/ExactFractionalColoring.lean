import Paper2Math.CanonicalFractionalColoring

/-!
Equality convention for fractional coloring. The constructed uniform matching
mixture covers every copy with exactly one unit after scaling. Exact coverage
is preserved through the real clipping/isolate transport and through aggregation
onto the finite family of all actual matchings. Thus the equality and covering
conventions attain the same literal output value of the implementation.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math
open Paper2

theorem uniform_real_mixture_exact_coverage {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (t : ℝ) (ht : 0 < t) (w : RealFractionalColoringWeights es)
    (hw : IsRealMatchingMixture es f (uniformRealCopyVector es t) w)
    (c : GraphCopy es) : realCopyCoverage es (scaleRealColoringWeights t w) c = 1 := by
  rw [real_copy_coverage_scale, hw.2.2 c]
  change t * t⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt ht)

/-- Exact coverage is a property of the actual constructed witness, not an
assumed normalization of arbitrary covers. -/
theorem executable_index_solver_exact_real_cover {n : Nat}
    (G : CompactInstance n) (ha : Active G) :
    ∃ w : RealFractionalColoringWeights G.support,
      IsRealFractionalColoring G.support G.capacity w ∧
      realColoringTotal w = (densityFractionValue (executableIndexSolver G ha).value : ℝ) ∧
      ∀ c, realCopyCoverage G.support w c = 1 := by
  let t := max (degreeBound G) (expandedFloorGamma G)
  have ht : (1 : Rat) ≤ t := le_trans (active_degree_bound_ge_one G ha) (le_max_left _ _)
  have hD : degreeBound G ≤ t := le_max_left _ _
  have hGamma : expandedFloorGamma G ≤ t := le_max_right _ _
  obtain ⟨w, hw⟩ := matching_polytope_rational_point_real_sufficiency G
    (uniformCopyVector G.support t) (uniform_matching_polytope_constraints G t ht hD hGamma)
  rw [uniform_copy_vector_cast] at hw
  have htpos : (0 : ℝ) < (t : ℝ) := by
    have : (0 : Rat) < t := lt_of_lt_of_le zero_lt_one ht
    exact_mod_cast this
  have hc := uniform_real_matching_mixture_gives_cover G.support G.capacity (t : ℝ) htpos w hw
  refine ⟨scaleRealColoringWeights (t : ℝ) w, hc.1, ?_, ?_⟩
  · rw [hc.2, executable_index_solver_formula]
    change ((max (degreeBound G) (expandedFloorGamma G) : Rat) : ℝ) = _
    rw [active_expanded_floor_normalization G ha]
  · exact uniform_real_mixture_exact_coverage G.support G.capacity (t : ℝ) htpos w hw

theorem real_unweights_coverage {n k : Nat} {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : RealFractionalColoringWeights fs)
    (c : GraphCopy es) :
    realCopyCoverage es (R.realUnweights w) c = realCopyCoverage fs w (R.forward c) := by
  have h := R.real_coverage_weights (R.realUnweights w) (R.forward c)
  rw [R.real_weights_unweights, R.backward_forward] at h
  exact h.symm

theorem prepared_exact_cover_pullback {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (h : prepareCapacityInput G = some P)
    (w : RealFractionalColoringWeights P.graph.support)
    (hw : IsRealFractionalColoring P.graph.support P.graph.capacity w)
    (hcov : ∀ c, realCopyCoverage P.graph.support w c = 1) :
    ∃ w' : RealFractionalColoringWeights G.support,
      IsRealFractionalColoring G.support G.capacity w' ∧
      realColoringTotal w' = realColoringTotal w ∧
      ∀ c, realCopyCoverage G.support w' c = 1 := by
  unfold prepareCapacityInput at h
  split at h
  · simp at h
  · rename_i hne
    have he := Option.some.inj h
    cases he
    change RealFractionalColoringWeights (trimSupport G.support) at w
    let R := trimRelabeling G.support
    refine ⟨R.realUnweights w, ?_, R.real_total_unweights w, ?_⟩
    · apply (clipped_trimmed_real_coloring_iff (G.toCompact hne) _).mpr
      change IsRealFractionalColoring (clippedTrimmedInstance (G.toCompact hne)).support
        (clippedTrimmedInstance (G.toCompact hne)).capacity (R.realWeights (R.realUnweights w))
      rw [R.real_weights_unweights]
      exact hw
    · intro c
      exact (real_unweights_coverage R w c).trans (hcov (R.forward c))

theorem general_capacity_index_exact_real_cover {n : Nat} (G : CapacityInput n) :
    ∃ w : RealFractionalColoringWeights G.support,
      IsRealFractionalColoring G.support G.capacity w ∧
      realColoringTotal w =
        (densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G)) : ℝ) ∧
      ∀ c, realCopyCoverage G.support w c = 1 := by
  unfold generalCapacityIndexSolver
  split
  · rename_i h
    change ∃ w : RealFractionalColoringWeights G.support,
      IsRealFractionalColoring G.support G.capacity w ∧
      realColoringTotal w = (densityFractionValue zeroDensityFraction : ℝ) ∧
      ∀ c, realCopyCoverage G.support w c = 1
    have he := (prepare_capacity_input_empty_iff G).mp h
    rw [zero_density_fraction_value, he]
    refine ⟨[], ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      cases hp
    · intro c
      cases c
    · simp [realColoringTotal]
    · intro c
      cases c
  · rename_i P h
    obtain ⟨w, hw, ht, hcov⟩ := executable_index_solver_exact_real_cover P.graph P.active
    obtain ⟨w', hw', ht', hcov'⟩ := prepared_exact_cover_pullback G P h w hw hcov
    exact ⟨w', hw', ht'.trans ht, hcov'⟩

theorem general_index_ram_exact_real_cover {n : Nat} (G : CapacityInput n) :
    ∃ w : RealFractionalColoringWeights G.support,
      IsRealFractionalColoring G.support G.capacity w ∧
      realColoringTotal w =
        (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) : ℝ) ∧
      ∀ c, realCopyCoverage G.support w c = 1 := by
  rw [GeneralIndexRAM.solve_refines]
  exact general_capacity_index_exact_real_cover G

def IsCanonicalExactColoring {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : CanonicalFractionalWeights es f) : Prop :=
  (∀ M, 0 ≤ w M) ∧ ∀ c, canonicalCopyCoverage w c = 1

def IsCanonicalExactIndex {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (t : ℝ) : Prop :=
  ∃ w : CanonicalFractionalWeights es f, IsCanonicalExactColoring es f w ∧
    canonicalColoringTotal w = t ∧
    ∀ w' : CanonicalFractionalWeights es f,
      IsCanonicalExactColoring es f w' → t ≤ canonicalColoringTotal w'

theorem canonical_exact_coloring_is_cover {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (w : CanonicalFractionalWeights es f)
    (hw : IsCanonicalExactColoring es f w) : IsCanonicalFractionalColoring es f w := by
  refine ⟨hw.1, ?_⟩
  intro c
  rw [hw.2 c]

theorem general_index_ram_exact_canonical_cover {n : Nat} (G : CapacityInput n) :
    ∃ w : CanonicalFractionalWeights G.support G.capacity,
      IsCanonicalExactColoring G.support G.capacity w ∧
      canonicalColoringTotal w =
        (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) : ℝ) := by
  obtain ⟨w, hw, ht, hcov⟩ := general_index_ram_exact_real_cover G
  refine ⟨realColoringToCanonical G.capacity w, ⟨?_, ?_⟩, ?_⟩
  · exact real_to_canonical_nonnegative G.support G.capacity w (fun p hp => (hw.1 p hp).1)
  · intro c
    rw [real_to_canonical_coverage G.support G.capacity w (fun p hp => (hw.1 p hp).2)]
    exact hcov c
  · rw [real_to_canonical_total G.support G.capacity w (fun p hp => (hw.1 p hp).2)]
    exact ht

theorem general_index_ram_is_canonical_exact_index {n : Nat} (G : CapacityInput n) :
    IsCanonicalExactIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) : ℝ) := by
  obtain ⟨w, hw, ht⟩ := general_index_ram_exact_canonical_cover G
  obtain ⟨_, _, _, hmin⟩ := general_index_ram_is_canonical_fractional_index G
  exact ⟨w, hw, ht, fun w' hw' => hmin w'
    (canonical_exact_coloring_is_cover G.support G.capacity w' hw')⟩

theorem canonical_exact_index_unique {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (a b : ℝ) (ha : IsCanonicalExactIndex es f a)
    (hb : IsCanonicalExactIndex es f b) : a = b := by
  obtain ⟨wa, hwa, hta, hmina⟩ := ha
  obtain ⟨wb, hwb, htb, hminb⟩ := hb
  have hab := hmina wb hwb
  have hba := hminb wa hwa
  rw [hta] at hba
  rw [htb] at hab
  exact le_antisymm hab hba

/-- The two conventions have precisely the same attained optimum for every
positive-capacity input covered by the manuscript, including the empty graph. -/
theorem covering_and_exact_fractional_index_iff {n : Nat} (G : CapacityInput n) (t : ℝ) :
    IsCanonicalFractionalIndex G.support G.capacity t ↔
      IsCanonicalExactIndex G.support G.capacity t := by
  constructor
  · intro h
    have hr := (canonical_fractional_index_iff_real G.support G.capacity t).mp h
    have he := general_index_ram_equals_any_real_index G t hr
    rw [← he]
    exact general_index_ram_is_canonical_exact_index G
  · intro h
    have he := canonical_exact_index_unique G.support G.capacity _ t
      (general_index_ram_is_canonical_exact_index G) h
    rw [← he]
    exact general_index_ram_is_canonical_fractional_index G

end Paper2Math
