import Paper2Math.RadialMembership
import Paper2Math.MatchingPolytopeClosure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Pseudo.Pi

noncomputable section
open scoped BigOperators
namespace Paper2Math.Radial
open Paper2

/-- Projection of the entire expanded matching hull onto the support coordinates. -/
theorem compact_hull_is_aggregate_image {n : Nat} (G : CompactInstance n) :
    aggregate (copyClass G.support) '' convexHull ℝ (matchingVertices G.support G.capacity) =
      convexHull ℝ (compactIntegerVertices G.support G.capacity) := by
  rw [(aggregate _).image_convexHull, ← selection_generators_eq_matching,
    aggregation_generator_image, count_generators_eq_integral]

private theorem mass_mono {n : Nat} (es : List (SupportEdge n))
    {x y : GraphCopy es → ℝ} (h : ∀ c, x c ≤ y c) (s : GraphCopySelection es) :
    realCopyMass es x s ≤ realCopyMass es y s := by
  simp only [realCopyMass, sum_copy_filter]
  exact Finset.sum_le_sum fun c _ => by split <;> simp [h]

private theorem rational_approx_from_below (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ a ∧ a - ε < (q : ℝ) := by
  rcases ha.eq_or_lt with hz | hp
  · subst a; exact ⟨0, by simp, by simp, by simpa⟩
  obtain ⟨q, hq, hqa⟩ := exists_rat_btwn (max_lt hp (sub_lt_self a hε))
  exact ⟨q, (le_max_left _ _).trans hq.le, hqa.le, (le_max_right _ _).trans_lt hq⟩

/-- Every real feasible expanded point belongs to the matching hull. Rational
approximants from below remain feasible and the hull of the finite family is closed. -/
theorem real_expanded_polytope_sufficiency {n : Nat} (G : CompactInstance n) :
    RealMatchingPolytopeSufficiency G := by
  classical
  intro x hx
  apply (matching_convex_hull_iff_mixture _ _ _).mp
  have hf : (matchingVertices G.support G.capacity).Finite := by
    rw [matching_vertices_range]; exact Set.finite_range _
  rw [← (hf.isClosed_convexHull ℝ).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  choose q hq0 hqx hnear using fun c => rational_approx_from_below (x c) ε (hx.1 c).1 hε
  have hq : MatchingPolytopeConstraints G q := by
    refine ⟨?_, ?_, ?_⟩
    · intro c
      exact ⟨by exact_mod_cast hq0 c, by exact_mod_cast (hqx c).trans (hx.1 c).2⟩
    · intro v
      have h := (mass_mono _ hqx _).trans (hx.2.1 v)
      rw [real_copy_mass_cast] at h
      exact_mod_cast h
    · intro U F
      have h := (mass_mono _ hqx _).trans (hx.2.2 U F)
      rw [real_copy_mass_cast] at h
      exact_mod_cast h
  refine ⟨fun c => (q c : ℝ), (matching_convex_hull_iff_mixture _ _ _).mpr
    (matching_polytope_rational_point_real_sufficiency G q hq), (dist_pi_lt_iff hε).mpr ?_⟩
  intro c
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hqx c))]
  linarith [hnear c]


def subsetMass {E : Type*} [Fintype E] (s : E → Bool) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ e ∈ Finset.univ.filter (fun e => s e = true), x e
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro a x; simp [Finset.mul_sum]

theorem subset_mass_sum {E : Type*} [Fintype E] (s : E → Bool) (x : E → ℝ) :
    subsetMass s x = ∑ e, if s e then x e else 0 := by simp [subsetMass, Finset.sum_filter]

theorem real_copy_mass_eq_subset {n : Nat} (es : List (SupportEdge n))
    (x : GraphCopy es → ℝ) (s : GraphCopySelection es) : realCopyMass es x s = subsetMass s x := by
  rw [subset_mass_sum, realCopyMass, sum_copy_filter]

private theorem mass_of_matching {n : Nat} (es : List (SupportEdge n))
    (M s : GraphCopySelection es) :
    subsetMass s (fun c => if M c then 1 else 0) = (matchingIntersectionSize es M s : ℝ) := by
  rw [matchingIntersectionSize, ← copy_set_card, subset_mass_sum, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  cases M c <;> cases s c <;> simp

/-- The box, degree, and all expanded blossom inequalities characterize arbitrary
real copy marginals, with no assumption on optimizer weights or denominators. -/
theorem expanded_hull_iff_real_constraints {n : Nat} (G : CompactInstance n)
    (x : GraphCopy G.support → ℝ) :
    x ∈ convexHull ℝ (matchingVertices G.support G.capacity) ↔ RealMatchingPolytopeConstraints G x := by
  classical
  constructor
  · intro hx
    have hb (s : GraphCopySelection G.support) (b : Nat)
        (hs : ∀ M, IsFMatching G.support G.capacity M → matchingIntersectionSize G.support M s ≤ b) :
        realCopyMass G.support x s ≤ b := by
      rw [real_copy_mass_eq_subset]
      apply convexHull_min _ (convex_halfSpace_le (subsetMass s).isLinear (b : ℝ)) hx
      rintro y ⟨M, hM, rfl⟩
      change subsetMass s _ ≤ _
      rw [mass_of_matching]; exact_mod_cast hs M hM
    refine ⟨?_, fun v => hb _ _ (fun M hM => hM v), fun U F => hb _ _ (matching_pair_floor_bound G U F)⟩
    intro c
    let π : (GraphCopy G.support → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj c
    constructor
    · apply convexHull_min _ (convex_halfSpace_ge π.isLinear 0) hx
      rintro y ⟨M, _, rfl⟩; change 0 ≤ if M c then (1 : ℝ) else 0
      split <;> norm_num
    · apply convexHull_min _ (convex_halfSpace_le π.isLinear 1) hx
      rintro y ⟨M, _, rfl⟩; change (if M c then (1 : ℝ) else 0) ≤ 1
      split <;> norm_num
  · intro hx
    exact (matching_convex_hull_iff_mixture _ _ _).mpr (real_expanded_polytope_sufficiency G x hx)

end Paper2Math.Radial
