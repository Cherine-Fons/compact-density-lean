import Paper2Math.RadialSymmetry

/-!
The aggregation image has exactly the integral bounded class-count generators.
All lifts select genuinely distinct copies, and preserve every constraint that
depends only on the class counts, including the vertex-capacity constraints.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math.Radial

variable {E C : Type*} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]

def classCounts (color : E → C) (M : Finset E) (c : C) : Nat :=
  (M.filter (fun e => color e = c)).card

def incidenceVector (M : Finset E) : E → ℝ := fun e => if e ∈ M then 1 else 0

omit [Fintype C] [DecidableEq E] in
theorem class_counts_le (color : E → C) (M : Finset E) (c : C) :
    classCounts color M c ≤ (fiber color c).card := by
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩

omit [Fintype C] in
theorem aggregate_incidence (color : E → C) (M : Finset E) :
    aggregate color (incidenceVector M) = fun c => (classCounts color M c : ℝ) := by
  ext c
  simp only [aggregate, LinearMap.coe_mk, AddHom.coe_mk, incidenceVector, fiber,
    Finset.sum_filter]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hset : (Finset.univ.filter (fun e => color e = c ∧ e ∈ M)) =
      M.filter (fun e => color e = c) := by ext e; simp [and_comm]
  simp only [← Finset.sum_filter, Finset.filter_filter]
  rw [hset]
  simp [classCounts]

omit [Fintype E] [DecidableEq E] in
/-- Summing class counts over any class predicate equals counting the copies
whose class has that predicate. -/
theorem class_counts_predicate (color : E → C) (M : Finset E)
    (P : C → Prop) [DecidablePred P] :
    (∑ c, if P c then classCounts color M c else 0) =
      (M.filter (fun e => P (color e))).card := by
  simp only [classCounts, Finset.card_filter]
  have hi (c : C) : (if P c then (∑ e ∈ M, if color e = c then 1 else 0) else 0) =
      ∑ e ∈ M, if color e = c then (if P c then 1 else 0) else 0 := by
    by_cases h : P c <;> simp [h]
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [eq_comm]

def selectFiber (color : E → C) (z : C → Nat)
    (hz : ∀ c, z c ≤ (fiber color c).card) (c : C) : Finset E :=
  (Finset.exists_subset_card_eq (hz c)).choose

omit [Fintype C] [DecidableEq E] in
theorem select_fiber_subset (color : E → C) (z : C → Nat)
    (hz : ∀ c, z c ≤ (fiber color c).card) (c : C) :
    selectFiber color z hz c ⊆ fiber color c :=
  (Finset.exists_subset_card_eq (hz c)).choose_spec.1

omit [Fintype C] [DecidableEq E] in
theorem select_fiber_card (color : E → C) (z : C → Nat)
    (hz : ∀ c, z c ≤ (fiber color c).card) (c : C) :
    (selectFiber color z hz c).card = z c :=
  (Finset.exists_subset_card_eq (hz c)).choose_spec.2

def liftCounts (color : E → C) (z : C → Nat)
    (hz : ∀ c, z c ≤ (fiber color c).card) : Finset E :=
  Finset.univ.filter (fun e => e ∈ selectFiber color z hz (color e))

omit [Fintype C] in
theorem lift_counts_recovers (color : E → C) (z : C → Nat)
    (hz : ∀ c, z c ≤ (fiber color c).card) :
    classCounts color (liftCounts color z hz) = z := by
  funext c
  have hset : (liftCounts color z hz).filter (fun e => color e = c) = selectFiber color z hz c := by
    ext e
    constructor
    · intro he
      obtain ⟨he, hc⟩ := Finset.mem_filter.mp he
      simpa [liftCounts, hc] using he
    · intro he
      have hc := (Finset.mem_filter.mp (select_fiber_subset color z hz c he)).2
      simp [liftCounts, hc, he]
  exact (congrArg Finset.card hset).trans (select_fiber_card color z hz c)

def countGenerators (color : E → C) (P : (C → Nat) → Prop) : Set (C → ℝ) :=
  {x | ∃ z : C → Nat, (∀ c, z c ≤ (fiber color c).card) ∧ P z ∧ x = fun c => (z c : ℝ)}

def selectionGenerators (color : E → C) (P : (C → Nat) → Prop) : Set (E → ℝ) :=
  {x | ∃ M : Finset E, P (classCounts color M) ∧ x = incidenceVector M}

omit [Fintype C] in
theorem aggregation_generator_image (color : E → C) (P : (C → Nat) → Prop) :
    aggregate color '' selectionGenerators color P = countGenerators color P := by
  ext x
  constructor
  · rintro ⟨y, ⟨M, hM, rfl⟩, rfl⟩
    exact ⟨classCounts color M, class_counts_le color M, hM, aggregate_incidence color M⟩
  · rintro ⟨z, hz, hP, rfl⟩
    let M := liftCounts color z hz
    have hM : classCounts color M = z := lift_counts_recovers color z hz
    refine ⟨incidenceVector M, ⟨M, hM ▸ hP, rfl⟩, ?_⟩
    rw [aggregate_incidence, hM]

omit [Fintype C] in
theorem selection_generators_permutation (color : E → C) (P : (C → Nat) → Prop)
    (σ : fiberPerms color) (x : E → ℝ) (hx : x ∈ selectionGenerators color P) :
    reindex σ.val x ∈ selectionGenerators color P := by
  obtain ⟨M, hM, rfl⟩ := hx
  let N := M.preimage σ.val σ.val.injective.injOn
  have hv : reindex σ.val (incidenceVector M) = incidenceVector N := by
    ext e
    simp [reindex, incidenceVector, N]
  have ha := fiber_perm_preserves_aggregate color σ (incidenceVector M)
  rw [hv, aggregate_incidence, aggregate_incidence] at ha
  have hc : classCounts color N = classCounts color M := by
    funext c
    exact_mod_cast congrFun ha c
  exact ⟨N, hc ▸ hM, hv⟩

omit [Fintype C] in
/-- Radial equivalence for the literal convex hull of bounded integral class
counts, under any collection of constraints on those counts. -/
theorem radial_integral_projection_iff (color : E → C) (P : (C → Nat) → Prop) (t : ℝ) :
    (fun c => ((fiber color c).card : ℝ) / t) ∈ convexHull ℝ (countGenerators color P) ↔
      (fun _ : E => t⁻¹) ∈ convexHull ℝ (selectionGenerators color P) := by
  rw [← aggregation_generator_image]
  exact radial_projection_iff color (selectionGenerators color P)
    (selection_generators_permutation color P) t

end Paper2Math.Radial
