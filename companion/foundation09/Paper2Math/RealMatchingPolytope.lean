import Paper2Math.RealColoringTransport
import Mathlib.Data.Rat.BigOperators

/-!
Real-valued matching-mixture semantics for the final fractional-index theorem.
The computational candidate is rational. A real convex decomposition at that
rational point suffices; rationality of the mixture coefficients is not assumed
or required. The mathematical sufficiency proposition remains explicit until
an actual polytope proof supplies it.
-/

namespace Paper2

def realCopyMass {n : Nat} (es : List (SupportEdge n)) (x : GraphCopy es → ℝ)
    (S : GraphCopySelection es) : ℝ :=
  (((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).map x).sum

def IsRealMatchingMixture {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (x : GraphCopy es → ℝ) (w : RealFractionalColoringWeights es) : Prop :=
  (∀ p ∈ w, 0 ≤ p.2 ∧ IsFMatching es f p.1) ∧ realColoringTotal w = 1 ∧
    ∀ c, realCopyCoverage es w c = x c

def InRealMatchingConvexHull {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (x : GraphCopy es → ℝ) : Prop :=
  ∃ w, IsRealMatchingMixture es f x w

def RealMatchingPolytopeConstraints {n : Nat} (G : CompactInstance n)
    (x : GraphCopy G.support → ℝ) : Prop :=
  (∀ c, 0 ≤ x c ∧ x c ≤ 1) ∧
  (∀ v, realCopyMass G.support x (copyIncident G.support v) ≤ (G.capacity v : ℝ)) ∧
  ∀ U, ∀ F : ExpandedBoundarySelection G.support U,
    realCopyMass G.support x (pairCopySet G.support U F) ≤
      (((shoreCapacity G U + expandedBoundaryCount G.support U F) / 2 : Nat) : ℝ)

def RealMatchingPolytopeSufficiency {n : Nat} (G : CompactInstance n) : Prop :=
  ∀ x, RealMatchingPolytopeConstraints G x →
    InRealMatchingConvexHull G.support G.capacity x

/-- Only rational marginal vectors are needed for the rational computational
candidate. The actual convex coefficients may be real. -/
def RationalPointRealMatchingSufficiency {n : Nat} (G : CompactInstance n) : Prop :=
  ∀ x : GraphCopy G.support → Rat, MatchingPolytopeConstraints G x →
    InRealMatchingConvexHull G.support G.capacity (fun c => (x c : ℝ))

theorem real_copy_mass_cast {n : Nat} (es : List (SupportEdge n))
    (x : GraphCopy es → Rat) (S : GraphCopySelection es) :
    realCopyMass es (fun c => (x c : ℝ)) S = (copyMass es x S : ℝ) := by
  simp [realCopyMass, copyMass, Rat.cast_list_sum, List.map_map, Function.comp_def]

theorem matching_polytope_constraints_cast {n : Nat} (G : CompactInstance n)
    (x : GraphCopy G.support → Rat) (hx : MatchingPolytopeConstraints G x) :
    RealMatchingPolytopeConstraints G (fun c => (x c : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor
    · change (0 : ℝ) ≤ (x c : ℝ)
      exact_mod_cast (hx.1 c).1
    · change (x c : ℝ) ≤ 1
      exact_mod_cast (hx.1 c).2
  · intro v
    rw [real_copy_mass_cast]
    exact_mod_cast hx.2.1 v
  · intro U F
    rw [real_copy_mass_cast]
    exact_mod_cast hx.2.2 U F

theorem real_polytope_gives_rational_point_sufficiency {n : Nat}
    (G : CompactInstance n) (hpoly : RealMatchingPolytopeSufficiency G) :
    RationalPointRealMatchingSufficiency G := by
  intro x hx
  exact hpoly (fun c => (x c : ℝ)) (matching_polytope_constraints_cast G x hx)

noncomputable def uniformRealCopyVector {n : Nat} (es : List (SupportEdge n)) (t : ℝ) :
    GraphCopy es → ℝ := fun _ => t⁻¹

theorem uniform_copy_vector_cast {n : Nat} (es : List (SupportEdge n)) (t : Rat) :
    (fun c => (uniformCopyVector es t c : ℝ)) = uniformRealCopyVector es (t : ℝ) := by
  funext c
  simp [uniformCopyVector, uniformRealCopyVector]

theorem uniform_real_matching_polytope_constraints {n : Nat}
    (G : CompactInstance n) (t : Rat) (ht : 1 ≤ t)
    (hD : degreeBound G ≤ t) (hGamma : expandedFloorGamma G ≤ t) :
    RealMatchingPolytopeConstraints G (uniformRealCopyVector G.support (t : ℝ)) := by
  rw [← uniform_copy_vector_cast]
  exact matching_polytope_constraints_cast G _
    (uniform_matching_polytope_constraints G t ht hD hGamma)

def scaleRealColoringWeights {n : Nat} {es : List (SupportEdge n)}
    (a : ℝ) (w : RealFractionalColoringWeights es) : RealFractionalColoringWeights es :=
  w.map fun p => (p.1, a * p.2)

theorem real_coloring_total_scale {n : Nat} (es : List (SupportEdge n))
    (a : ℝ) (w : RealFractionalColoringWeights es) :
    realColoringTotal (scaleRealColoringWeights a w) = a * realColoringTotal w := by
  induction w with
  | nil => simp [realColoringTotal, scaleRealColoringWeights]
  | cons p w ih =>
    simp only [scaleRealColoringWeights, List.map_cons, realColoringTotal,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]

theorem real_copy_coverage_scale {n : Nat} (es : List (SupportEdge n))
    (a : ℝ) (w : RealFractionalColoringWeights es) (c : GraphCopy es) :
    realCopyCoverage es (scaleRealColoringWeights a w) c = a * realCopyCoverage es w c := by
  induction w with
  | nil => simp [realCopyCoverage, scaleRealColoringWeights]
  | cons p w ih =>
    simp only [scaleRealColoringWeights, List.map_cons, realCopyCoverage,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    cases p.1 c <;> simp

theorem uniform_real_matching_mixture_gives_cover {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (t : ℝ) (ht : 0 < t) (w : RealFractionalColoringWeights es)
    (hw : IsRealMatchingMixture es f (uniformRealCopyVector es t) w) :
    IsRealFractionalColoring es f (scaleRealColoringWeights t w) ∧
      realColoringTotal (scaleRealColoringWeights t w) = t := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨mul_nonneg (le_of_lt ht) (hw.1 q hq).1, (hw.1 q hq).2⟩
  · intro c
    rw [real_copy_coverage_scale, hw.2.2 c]
    change 1 ≤ t * t⁻¹
    rw [mul_inv_cancel₀ (ne_of_gt ht)]
  · rw [real_coloring_total_scale, hw.2.1, mul_one]

/-- An actual real mixture at the rational candidate yields an actual real
cover of exactly the candidate total. No rationalized mixture is required. -/
theorem candidate_real_cover_of_rational_point_polytope {n : Nat}
    (G : CompactInstance n) (ha : Active G)
    (hpoly : RationalPointRealMatchingSufficiency G) :
    ∃ w : RealFractionalColoringWeights G.support,
      IsRealFractionalColoring G.support G.capacity w ∧
      realColoringTotal w = ((max (degreeBound G) (expandedFloorGamma G) : Rat) : ℝ) := by
  let t := max (degreeBound G) (expandedFloorGamma G)
  have ht : (1 : Rat) ≤ t := le_trans (active_degree_bound_ge_one G ha) (le_max_left _ _)
  have hD : degreeBound G ≤ t := le_max_left _ _
  have hGamma : expandedFloorGamma G ≤ t := le_max_right _ _
  obtain ⟨w, hw⟩ := hpoly (uniformCopyVector G.support t)
    (uniform_matching_polytope_constraints G t ht hD hGamma)
  rw [uniform_copy_vector_cast] at hw
  have htpos : (0 : ℝ) < (t : ℝ) := by
    have : (0 : Rat) < t := lt_of_lt_of_le zero_lt_one ht
    exact_mod_cast this
  exact ⟨scaleRealColoringWeights (t : ℝ) w,
    uniform_real_matching_mixture_gives_cover G.support G.capacity (t : ℝ) htpos w hw⟩

/-- Exact real optimality for the active implemented index. The sole mathematical
premise is convex decomposition at rational feasible points. -/
theorem executable_index_solver_real_index_of_rational_point_polytope {n : Nat}
    (G : CompactInstance n) (ha : Active G)
    (hpoly : RationalPointRealMatchingSufficiency G) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (executableIndexSolver G ha).value : ℝ) := by
  obtain ⟨w, hw, ht⟩ := candidate_real_cover_of_rational_point_polytope G ha hpoly
  refine ⟨w, hw, ?_, ?_⟩
  · rw [ht, executable_index_solver_formula, active_expanded_floor_normalization G ha]
  · intro w' hw'
    exact executable_index_solver_real_lower_bound G ha w' hw'

theorem general_index_real_index_of_rational_point_polytope {n : Nat}
    (G : CapacityInput n)
    (hpoly : ∀ P, prepareCapacityInput G = some P →
      RationalPointRealMatchingSufficiency P.graph) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G)) : ℝ) := by
  unfold generalCapacityIndexSolver
  split
  · rename_i h
    change IsRealFractionalIndex G.support G.capacity (densityFractionValue zeroDensityFraction : ℝ)
    rw [zero_density_fraction_value]
    have he := (prepare_capacity_input_empty_iff G).mp h
    rw [he]
    simpa using empty_support_real_fractional_index G.capacity
  · rename_i P h
    apply (prepared_capacity_input_real_index G P h _).mpr
    exact executable_index_solver_real_index_of_rational_point_polytope P.graph P.active (hpoly P h)

/-- This certificate is about the actual counted implementation and the
original-capacity real covering program. -/
theorem general_index_ram_real_index_of_rational_point_polytope {n : Nat}
    (G : CapacityInput n)
    (hpoly : ∀ P, prepareCapacityInput G = some P →
      RationalPointRealMatchingSufficiency P.graph) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) : ℝ) := by
  rw [GeneralIndexRAM.solve_refines]
  exact general_index_real_index_of_rational_point_polytope G hpoly

end Paper2
