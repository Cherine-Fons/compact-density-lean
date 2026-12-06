import Paper2Math.OrdinaryMatching

/-!
Finite probability laws for actual ordinary matchings. This is the convex-hull
representation step, with no additional matching-polytope hypothesis.
-/

noncomputable section
open scoped BigOperators
open OAI.MatchingEntropy

namespace Paper2Math

/-- A point in the convex hull of a finite family is the exact mean of a
nonnegative probability law on that family, including repeated family values. -/
theorem finite_convex_hull_law {I E : Type*} [Fintype I] [DecidableEq I]
    (f : I → E → ℝ) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (Set.range f)) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ e, (∑ i, p i * f i e) = x e := by
  let mean : (I → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun p e => ∑ i, p i * f i e
      map_add' := by
        intro p q
        ext e
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a p
        ext e
        simp [mul_assoc, Finset.mul_sum] }
  have hc : Convex ℝ (mean '' probabilitySimplex I) :=
    (convex_probabilitySimplex I).linear_image mean
  have hs : Set.range f ⊆ mean '' probabilitySimplex I := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, single_mem_probabilitySimplex i, ?_⟩
    ext e
    simp [mean, Pi.single_apply, ite_mul]
  obtain ⟨p, hp, he⟩ := convexHull_min hs hc hx
  refine ⟨p, hp.1, hp.2, ?_⟩
  intro e
  exact congrFun he e

namespace Ordinary

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Every feasible ordinary matching vector has an actual finite matching
probability law with exactly its prescribed edge marginals. -/
theorem constraints_law (G : LooplessGraph V E) (x : E → ℝ)
    (hx : Constraints G x) :
    ∃ p : Matching G → ℝ, (∀ M, 0 ≤ p M) ∧ (∑ M, p M) = 1 ∧
      ∀ e, (∑ M, p M * indicator G M e) = x e := by
  exact finite_convex_hull_law (indicator G) x (constraints_mem_convexHull G x hx)

end Ordinary
end Paper2Math
