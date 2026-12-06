import Paper2Math.OrdinaryMixture
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Finite

/-!
Finite averaging inside parallel classes.  The proof works over real vectors
and proves the precise radial lifting statement; no matching-polytope
description or integrality theorem is used in this averaging argument.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math.Radial

variable {E C : Type*} [Fintype E] [DecidableEq E] [DecidableEq C]

def fiber (color : E → C) (c : C) : Finset E := Finset.univ.filter (fun e => color e = c)

def aggregate (color : E → C) : (E → ℝ) →ₗ[ℝ] (C → ℝ) where
  toFun x c := ∑ e ∈ fiber color c, x e
  map_add' := by intro x y; ext c; simp [Finset.sum_add_distrib]
  map_smul' := by intro a x; ext c; simp [Finset.mul_sum]

def fiberPerms (color : E → C) : Subgroup (Equiv.Perm E) where
  carrier := {σ | ∀ e, color (σ e) = color e}
  one_mem' := by intro e; rfl
  mul_mem' := by intro σ τ hσ hτ e; exact (hσ (τ e)).trans (hτ e)
  inv_mem' := by
    intro σ hσ e
    have h := hσ (σ.symm e)
    simpa using h.symm

instance fiberPermFintype (color : E → C) : Fintype (fiberPerms color) := Fintype.ofFinite _

def reindex (σ : Equiv.Perm E) : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x := x ∘ σ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def fiberAverage (color : E → C) (x : E → ℝ) : E → ℝ :=
  ∑ σ : fiberPerms color, (Fintype.card (fiberPerms color) : ℝ)⁻¹ • reindex σ.val x

omit [DecidableEq E] in
theorem fiber_perm_preserves_aggregate (color : E → C) (σ : fiberPerms color)
    (x : E → ℝ) : aggregate color (reindex σ.val x) = aggregate color x := by
  ext c
  change (∑ e ∈ fiber color c, x (σ.val e)) = ∑ e ∈ fiber color c, x e
  simp only [fiber, Finset.sum_filter]
  exact Fintype.sum_equiv σ.val _ _ (fun e => by simp [σ.property e])

omit [DecidableEq E] in
theorem average_preserves_aggregate (color : E → C) (x : E → ℝ) :
    aggregate color (fiberAverage color x) = aggregate color x := by
  have hn : (Fintype.card (fiberPerms color) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold fiberAverage
  rw [map_sum]
  simp_rw [map_smul, fiber_perm_preserves_aggregate]
  ext c
  simp [hn]

def fiberSwap (color : E → C) (e d : E) (h : color e = color d) : fiberPerms color :=
  ⟨Equiv.swap e d, by
    intro a
    by_cases hae : a = e
    · subst a; simpa using h.symm
    by_cases had : a = d
    · subst a; simpa using h
    · rw [Equiv.swap_apply_of_ne_of_ne hae had]⟩

omit [DecidableEq C] in
theorem average_constant_on_fiber (color : E → C) (x : E → ℝ)
    (e d : E) (h : color e = color d) : fiberAverage color x e = fiberAverage color x d := by
  let τ := fiberSwap color e d h
  have hs : (∑ σ : fiberPerms color, x (σ.val e)) =
      ∑ σ : fiberPerms color, x (σ.val d) := by
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => by
      change x (σ.val e) = x (σ.val (Equiv.swap e d d))
      simp)
  simp only [fiberAverage, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reindex,
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hs]

omit [DecidableEq E] [DecidableEq C] in
theorem average_mem_convex (color : E → C) (K : Set (E → ℝ)) (hK : Convex ℝ K)
    (hperm : ∀ σ : fiberPerms color, ∀ x ∈ K, reindex σ.val x ∈ K)
    (x : E → ℝ) (hx : x ∈ K) : fiberAverage color x ∈ K := by
  have hn : (Fintype.card (fiberPerms color) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply hK.sum_mem (t := Finset.univ)
  · intro σ _; positivity
  · simp [hn]
  · intro σ _; exact hperm σ x hx

theorem average_uniform_of_aggregate (color : E → C) (x : E → ℝ) (t : ℝ)
    (hx : ∀ c, aggregate color x c = (fiber color c).card / t) :
    fiberAverage color x = fun _ => t⁻¹ := by
  ext e
  have hcard : 0 < (fiber color (color e)).card := by
    apply Finset.card_pos.mpr
    exact ⟨e, by simp [fiber]⟩
  have hn : ((fiber color (color e)).card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcard)
  have hc : aggregate color (fiberAverage color x) (color e) =
      ((fiber color (color e)).card : ℝ) * fiberAverage color x e := by
    change (∑ a ∈ fiber color (color e), fiberAverage color x a) = _
    calc
      _ = ∑ _a ∈ fiber color (color e), fiberAverage color x e := by
        apply Finset.sum_congr rfl
        intro a ha
        exact average_constant_on_fiber color x a e ((Finset.mem_filter.mp ha).2)
      _ = _ := by simp [nsmul_eq_mul]
  rw [average_preserves_aggregate, hx] at hc
  apply (mul_left_cancel₀ hn)
  rw [← hc, div_eq_mul_inv]

omit [Fintype E] [DecidableEq E] [DecidableEq C] in
theorem hull_permutation_invariant (color : E → C) (A : Set (E → ℝ))
    (hA : ∀ σ : fiberPerms color, ∀ x ∈ A, reindex σ.val x ∈ A)
    (σ : fiberPerms color) (x : E → ℝ) (hx : x ∈ convexHull ℝ A) :
    reindex σ.val x ∈ convexHull ℝ A := by
  have h := Set.mem_image_of_mem (reindex σ.val) hx
  rw [(reindex σ.val).image_convexHull] at h
  exact convexHull_mono (Set.image_subset_iff.mpr (hA σ)) h

/-- The aggregation image of an invariant polytope contains its radial class
vector exactly when the original polytope contains the uniform copy vector. -/
theorem radial_projection_iff (color : E → C) (A : Set (E → ℝ))
    (hA : ∀ σ : fiberPerms color, ∀ x ∈ A, reindex σ.val x ∈ A) (t : ℝ) :
    (fun c => ((fiber color c).card : ℝ) / t) ∈
        convexHull ℝ (aggregate color '' A) ↔
      (fun _ : E => t⁻¹) ∈ convexHull ℝ A := by
  constructor
  · intro hx
    rw [← (aggregate color).image_convexHull] at hx
    obtain ⟨x, hx, hagg⟩ := hx
    have ha := average_mem_convex color (convexHull ℝ A) (convex_convexHull ℝ A)
      (hull_permutation_invariant color A hA) x hx
    rw [average_uniform_of_aggregate color x t (fun c => congrFun hagg c)] at ha
    exact ha
  · intro hx
    rw [← (aggregate color).image_convexHull]
    refine ⟨(fun _ => t⁻¹), hx, ?_⟩
    ext c
    simp [aggregate, div_eq_mul_inv]

end Paper2Math.Radial
