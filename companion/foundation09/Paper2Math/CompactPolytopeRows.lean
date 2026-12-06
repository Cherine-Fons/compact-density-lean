import Paper2Math.CompactPolytopeProjection

noncomputable section
open scoped BigOperators
namespace Paper2Math.Radial
open Paper2

abbrev EdgeClass {n : Nat} (G : CompactInstance n) := SupportClass G.support

def uniformClassLift {n : Nat} (G : CompactInstance n) (z : EdgeClass G → ℝ)
    (c : GraphCopy G.support) : ℝ := z (copyClass G.support c) / (unitCopyRecord G.support c).multiplicity

private theorem fiber_sum_const {n : Nat} (G : CompactInstance n) (e : EdgeClass G)
    (x : GraphCopy G.support → ℝ) (b : ℝ) (h : ∀ c, copyClass G.support c = e → x c = b) :
    aggregate (copyClass G.support) x e = (e.val.multiplicity : ℝ) * b := by
  change ∑ c ∈ fiber _ e, x c = _
  calc
    _ = ∑ _c ∈ fiber (copyClass G.support) e, b :=
      Finset.sum_congr rfl fun c hc => h c (Finset.mem_filter.mp hc).2
    _ = _ := by simp [copy_class_fiber_card, nsmul_eq_mul]

theorem aggregate_uniform_class_lift {n : Nat} (G : CompactInstance n) (z : EdgeClass G → ℝ) :
    aggregate (copyClass G.support) (uniformClassLift G z) = z := by
  ext e
  have hn : (e.val.multiplicity : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt e.val.multiplicity_pos)
  rw [fiber_sum_const G e _ (z e / e.val.multiplicity)]
  · field_simp
  · intro c h; change z (copyClass G.support c) / ((copyClass G.support c).val.multiplicity : ℝ) = _
    rw [h]

/-- Equal splitting within parallel classes tests all compact marginals. -/
theorem compact_hull_iff_uniform_lift {n : Nat} (G : CompactInstance n) (z : EdgeClass G → ℝ) :
    z ∈ convexHull ℝ (compactIntegerVertices G.support G.capacity) ↔
      uniformClassLift G z ∈ convexHull ℝ (matchingVertices G.support G.capacity) := by
  rw [← compact_hull_is_aggregate_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hperm := selection_generators_permutation (copyClass G.support) (CompactCapacityCounts G.support G.capacity)
    rw [selection_generators_eq_matching] at hperm
    have ha := average_mem_convex (copyClass G.support) _ (convex_convexHull ℝ _)
      (hull_permutation_invariant _ _ hperm) x hx
    convert ha using 1
    ext c
    have he := fiber_sum_const G (copyClass G.support c) (fiberAverage (copyClass G.support) x) _
      (fun d hd => average_constant_on_fiber _ x d c hd)
    rw [average_preserves_aggregate] at he
    change _ / ((copyClass G.support c).val.multiplicity : ℝ) = _
    apply (div_eq_iff ?_).mpr
    · rw [he, mul_comm]
    · exact_mod_cast Nat.ne_of_gt (unitCopyRecord G.support c).multiplicity_pos
  · intro hx; exact ⟨_, hx, aggregate_uniform_class_lift G z⟩

/-- A compact subset sum is the sum of the weights of its copies. -/
theorem aggregate_subset_mass {n : Nat} (G : CompactInstance n) (s : EdgeClass G → Bool)
    (x : GraphCopy G.support → ℝ) :
    subsetMass s (aggregate (copyClass G.support) x) = subsetMass (fun c => s (copyClass G.support c)) x := by
  classical
  rw [subset_mass_sum, subset_mass_sum]
  have he (e : EdgeClass G) : (if s e then aggregate (copyClass G.support) x e else 0) =
      ∑ c : GraphCopy G.support, if copyClass G.support c = e then (if s e then x c else 0) else 0 := by
    cases s e <;> simp [aggregate, fiber, Finset.sum_filter]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _; simp

def selectedMultiplicity {n : Nat} (G : CompactInstance n) (s : EdgeClass G → Bool) : Nat :=
  ∑ e, if s e then e.val.multiplicity else 0

def CompactBlossomConstraints {n : Nat} (G : CompactInstance n) (z : EdgeClass G → ℝ) : Prop :=
  (∀ e, 0 ≤ z e ∧ z e ≤ (e.val.multiplicity : ℝ)) ∧
  (∀ v, subsetMass (fun e : EdgeClass G => decide (e.val.u = v ∨ e.val.v = v)) z ≤ G.capacity v) ∧
  ∀ (U : Shore n) (s : EdgeClass G → Bool), (∀ e, s e = true → edgeCrosses U e.val = true) →
    (shoreCapacity G U + selectedMultiplicity G s) % 2 = 1 →
    subsetMass (fun e : EdgeClass G => edgeIsInternal U e.val || s e) z ≤
      (((shoreCapacity G U + selectedMultiplicity G s) / 2 : Nat) : ℝ)

theorem global_count_as_mass {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U) :
    (expandedBoundaryCount G.support U F : ℝ) = subsetMass (globalBoundarySelection G.support U F) (fun _ => 1) := by
  rw [expanded_boundary_count_global_cardinality]
  change (copySetSize _ _ : ℝ) = _
  rw [← copy_set_card]; simp [subsetMass]

theorem selected_multiplicity_as_mass {n : Nat} (G : CompactInstance n) (s : EdgeClass G → Bool) :
    (selectedMultiplicity G s : ℝ) = subsetMass (fun c => s (copyClass G.support c)) (fun _ => 1) := by
  rw [← aggregate_subset_mass]
  have h (e : EdgeClass G) : aggregate (copyClass G.support) (fun _ => (1 : ℝ)) e = (e.val.multiplicity : ℝ) := by
    simpa using (fiber_sum_const G e (fun _ => 1) 1 (by simp))
  simp [subset_mass_sum, h, selectedMultiplicity]

theorem lift_subset_mass {n : Nat} (G : CompactInstance n) (z : EdgeClass G → ℝ) (s : EdgeClass G → Bool) :
    subsetMass (fun c => s (copyClass G.support c)) (uniformClassLift G z) = subsetMass s z := by
  rw [← aggregate_subset_mass, aggregate_uniform_class_lift]

theorem compact_hull_satisfies_blossoms {n : Nat} (G : CompactInstance n) (z : EdgeClass G → ℝ)
    (hz : z ∈ convexHull ℝ (compactIntegerVertices G.support G.capacity)) : CompactBlossomConstraints G z := by
  classical
  have hx := (expanded_hull_iff_real_constraints _ _).mp ((compact_hull_iff_uniform_lift G z).mp hz)
  refine ⟨?_, ?_, ?_⟩
  · intro e
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (fiber (copyClass G.support) e).card by rw [copy_class_fiber_card]; exact e.val.multiplicity_pos)
    have he := (Finset.mem_filter.mp hc).2
    have hb := hx.1 c
    change 0 ≤ z (copyClass G.support c) / ((copyClass G.support c).val.multiplicity : ℝ) ∧ z (copyClass G.support c) / ((copyClass G.support c).val.multiplicity : ℝ) ≤ 1 at hb
    rw [he] at hb
    have hq : (0 : ℝ) < e.val.multiplicity := by exact_mod_cast e.val.multiplicity_pos
    exact ⟨by simpa using (le_div_iff₀ hq).mp hb.1, by simpa using (div_le_iff₀ hq).mp hb.2⟩
  · intro v
    rw [← lift_subset_mass G z]
    exact (real_copy_mass_eq_subset _ _ _ ▸ hx.2.1 v)
  · intro U s hs _
    let B : GraphCopySelection G.support := fun c => s (copyClass G.support c)
    let F : ExpandedBoundarySelection G.support U := fun a => B (liftFilteredUnitCopy (edgeCrosses U) G.support a)
    have he : globalBoundarySelection G.support U F = B := global_boundary_selection_roundtrip _ _ B (fun c hc => hs _ hc)
    have hn : expandedBoundaryCount G.support U F = selectedMultiplicity G s := by
      apply Nat.cast_injective (R := ℝ)
      rw [global_count_as_mass, he, selected_multiplicity_as_mass]
    have h := hx.2.2 U F
    rw [real_copy_mass_eq_subset, hn] at h
    rw [← lift_subset_mass G z]
    convert h using 1
    rw [show pairCopySet G.support U F = (fun c => edgeIsInternal U (unitCopyRecord G.support c) || B c) by unfold pairCopySet; rw [he]]
    rfl

end Paper2Math.Radial
