import Paper2Math.CompactPolytopeRows

noncomputable section
open scoped BigOperators
namespace Paper2Math.Radial
open Paper2

private def copySlack {n : Nat} (G : CompactInstance n) (U : Shore n)
    (s : GraphCopySelection G.support) (x : GraphCopy G.support → ℝ) (c : GraphCopy G.support) : ℝ :=
  if s c then 1 - x c else if edgeCrosses U (unitCopyRecord G.support c) then x c else 0

private theorem slack_nonneg {n : Nat} (G : CompactInstance n) (U : Shore n)
    (s : GraphCopySelection G.support) {x : GraphCopy G.support → ℝ}
    (hx : ∀ c, 0 ≤ x c ∧ x c ≤ 1) (c : GraphCopy G.support) : 0 ≤ copySlack G U s x c := by
  unfold copySlack; split
  · exact sub_nonneg.mpr (hx c).2
  · split <;> simp [hx]

private theorem edge_slack_bound (u v b : Bool) (w : ℝ) (hb : b = true → xor u v = true) :
    2 * (if (u && v) || b then w else 0) +
      (if b then 1-w else if xor u v then w else 0) ≤
      ((if u then w else 0) + (if v then w else 0)) + (if b then 1 else 0) := by
  cases u <;> cases v <;> cases b <;> simp_all <;> linarith

private theorem floor_slack_bound {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U) (x : GraphCopy G.support → ℝ)
    (hd : ∀ v, realCopyMass G.support x (copyIncident G.support v) ≤ G.capacity v) :
    2 * realCopyMass G.support x (pairCopySet G.support U F) +
      ∑ c, copySlack G U (globalBoundarySelection G.support U F) x c ≤
      (shoreCapacity G U : ℝ) + expandedBoundaryCount G.support U F := by
  classical
  let R := Finset.univ.filter (fun v => U v = true)
  have hcap : (shoreCapacity G U : ℝ) = ∑ v ∈ R, (G.capacity v : ℝ) := by
    have hn : shoreCapacity G U = ∑ v ∈ R, G.capacity v := by
      unfold shoreCapacity selectedVertices
      rw [← List.sum_toFinset _ ((List.nodup_finRange n).filter U)]
      simp [R, List.toFinset_filter]
    exact_mod_cast hn
  have hsum : ∑ v ∈ R, (copyGraph G.support).degree x v ≤ (shoreCapacity G U : ℝ) := by
    rw [hcap]; apply Finset.sum_le_sum; intro v _
    rw [copy_graph_degree_real_mass]; exact hd v
  rw [Ordinary.sum_degree] at hsum
  rw [global_count_as_mass, real_copy_mass_eq_subset, subset_mass_sum, subset_mass_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply le_trans _ (add_le_add hsum le_rfl)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro c _
  have hs := global_boundary_selection_crosses G.support U F c
  simp only [copyGraph, R, Finset.mem_filter, Finset.mem_univ, true_and, copySlack, pairCopySet]
  exact edge_slack_bound _ _ _ _ hs

private theorem mixed_slack {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U) (z : EdgeClass G → ℝ)
    (hb : ∀ c, 0 ≤ uniformClassLift G z c ∧ uniformClassLift G z c ≤ 1)
    (a b : GraphCopy G.support) (he : copyClass G.support a = copyClass G.support b)
    (ha : globalBoundarySelection G.support U F a = true)
    (hb' : globalBoundarySelection G.support U F b = false) :
    1 ≤ ∑ c, copySlack G U (globalBoundarySelection G.support U F) (uniformClassLift G z) c := by
  classical
  have hab : a ≠ b := by intro h; subst b; simp_all
  have her : unitCopyRecord G.support a = unitCopyRecord G.support b := congrArg Subtype.val he
  have hc := global_boundary_selection_crosses G.support U F a ha
  rw [her] at hc
  let g := copySlack G U (globalBoundarySelection G.support U F) (uniformClassLift G z)
  have hle : ∑ c ∈ ({a,b} : Finset _), g c ≤ ∑ c, g c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => slack_nonneg G U _ hb c)
  have hEq : uniformClassLift G z a = uniformClassLift G z b := by simp [uniformClassLift, he, her]
  simpa [g, hab, copySlack, ha, hb', hc, hEq] using hle

private theorem floor_of_even_or_mixed (u v : Nat) (w slack : ℝ)
    (h : 2*w + slack ≤ (u : ℝ) + (v : ℝ)) (hn : 0 ≤ slack)
    (he : (u+v)%2=0 ∨ 1≤slack) : w ≤ (((u+v)/2 : Nat) : ℝ) := by
  have hr : (u+v)%2 ≤ 1 := by omega
  have hi : 2*((u+v)/2) + (u+v)%2 = u+v := by omega
  have hi' := congrArg (fun k : Nat => (k : ℝ)) hi
  push_cast at hi'
  rcases he with he | he
  · rw [he] at hi'; push_cast at hi'; linarith
  · have hr' : (((u+v)%2 : Nat) : ℝ) ≤ 1 := by exact_mod_cast hr
    linarith

theorem compact_blossoms_give_expanded_constraints {n : Nat} (G : CompactInstance n)
    (z : EdgeClass G → ℝ) (hz : CompactBlossomConstraints G z) :
    RealMatchingPolytopeConstraints G (uniformClassLift G z) := by
  classical
  let x := uniformClassLift G z
  have hb (c : GraphCopy G.support) : 0 ≤ x c ∧ x c ≤ 1 := by
    have h := hz.1 (copyClass G.support c)
    have hp : (0 : ℝ) < (unitCopyRecord G.support c).multiplicity := by exact_mod_cast (unitCopyRecord G.support c).multiplicity_pos
    exact ⟨div_nonneg h.1 hp.le, (div_le_iff₀ hp).mpr (by simpa only [one_mul, copyClass] using h.2)⟩
  have hd (v : Fin n) : realCopyMass G.support x (copyIncident G.support v) ≤ G.capacity v := by
    rw [real_copy_mass_eq_subset]
    exact (lift_subset_mass G z (fun e => decide (e.val.u=v ∨ e.val.v=v))) ▸ hz.2.1 v
  refine ⟨hb, hd, ?_⟩
  intro U F
  let B := globalBoundarySelection G.support U F
  let sl := ∑ c, copySlack G U B x c
  have hf := floor_slack_bound G U F x hd
  have hn : 0 ≤ sl := Finset.sum_nonneg (fun c _ => slack_nonneg G U B hb c)
  by_cases heven : (shoreCapacity G U + expandedBoundaryCount G.support U F)%2 = 0
  · exact floor_of_even_or_mixed _ _ _ sl hf hn (.inl heven)
  by_cases hm : ∃ a b, copyClass G.support a = copyClass G.support b ∧ B a = true ∧ B b = false
  · obtain ⟨a, b, he, ha, hb'⟩ := hm
    exact floor_of_even_or_mixed _ _ _ sl hf hn (.inr (mixed_slack G U F z hb a b he ha hb'))
  let s : EdgeClass G → Bool := fun e => decide (∃ c, copyClass G.support c = e ∧ B c = true)
  have hsel (c : GraphCopy G.support) : B c = s (copyClass G.support c) := by
    cases hc : B c
    · by_contra h
      have hs : s (copyClass G.support c) = true := by simpa using h
      obtain ⟨a, ha, ht⟩ := of_decide_eq_true hs
      exact hm ⟨a,c,ha,ht,hc⟩
    · symm; exact decide_eq_true ⟨c, rfl, hc⟩
  have hbound (e : EdgeClass G) (hs : s e = true) : edgeCrosses U e.val = true := by
    obtain ⟨c, rfl, hc⟩ := of_decide_eq_true hs
    exact global_boundary_selection_crosses _ _ _ c hc
  have hcount : expandedBoundaryCount G.support U F = selectedMultiplicity G s := by
    apply Nat.cast_injective (R := ℝ)
    rw [global_count_as_mass, selected_multiplicity_as_mass, show globalBoundarySelection G.support U F = _ from funext hsel]
  have hodd : (shoreCapacity G U + selectedMultiplicity G s)%2 = 1 := by rw [← hcount]; omega
  have h := hz.2.2 U s hbound hodd
  rw [← lift_subset_mass G z] at h
  rw [real_copy_mass_eq_subset, hcount]
  have he : pairCopySet G.support U F = (fun c => edgeIsInternal U (unitCopyRecord G.support c) || s (copyClass G.support c)) := by
    unfold pairCopySet; rw [show globalBoundarySelection G.support U F = _ from funext hsel]
  rw [he]; exact h

/-- The full compact capacitated b-matching polytope on the paper's loopless support,
for every real support vector. The last row ranges over all whole-class odd pairs. -/
theorem compact_hull_iff_blossom_constraints {n : Nat} (G : CompactInstance n) (z : EdgeClass G → ℝ) :
    z ∈ convexHull ℝ (compactIntegerVertices G.support G.capacity) ↔ CompactBlossomConstraints G z := by
  refine ⟨compact_hull_satisfies_blossoms G z, fun hz => (compact_hull_iff_uniform_lift _ _).mpr ?_⟩
  exact (expanded_hull_iff_real_constraints _ _).mpr (compact_blossoms_give_expanded_constraints G z hz)

private theorem internal_boundary_sum {n : Nat} (G : CompactInstance n) (z : EdgeClass G → ℝ)
    (U : Shore n) (s : EdgeClass G → Bool) (hs : ∀ e, s e = true → edgeCrosses U e.val = true) :
    subsetMass (fun e : EdgeClass G => edgeIsInternal U e.val || s e) z =
      subsetMass (fun e : EdgeClass G => edgeIsInternal U e.val) z + subsetMass s z := by
  rw [subset_mass_sum, subset_mass_sum, subset_mass_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  have h := hs e
  cases hu : U e.val.u <;> cases hv : U e.val.v <;> cases he : s e <;>
    simp_all [edgeIsInternal, edgeCrosses]

/-- Explicit support-coordinate H-description with the printed sum of the internal
and selected-boundary masses. Oddness forces the shore to be nonempty. -/
theorem compact_hull_iff_box_degree_odd_blossoms {n : Nat} (G : CompactInstance n) (z : EdgeClass G → ℝ) :
    z ∈ convexHull ℝ (compactIntegerVertices G.support G.capacity) ↔
      (∀ e, 0 ≤ z e ∧ z e ≤ (e.val.multiplicity : ℝ)) ∧
      (∀ v, subsetMass (fun e : EdgeClass G => decide (e.val.u = v ∨ e.val.v = v)) z ≤ G.capacity v) ∧
      ∀ (U : Shore n) (s : EdgeClass G → Bool), (∃ v, U v = true) →
        (∀ e, s e = true → edgeCrosses U e.val = true) →
        (shoreCapacity G U + selectedMultiplicity G s) % 2 = 1 →
        subsetMass (fun e : EdgeClass G => edgeIsInternal U e.val) z + subsetMass s z ≤
          (((shoreCapacity G U + selectedMultiplicity G s) / 2 : Nat) : ℝ) := by
  rw [compact_hull_iff_blossom_constraints]
  constructor
  · intro h; refine ⟨h.1,h.2.1,?_⟩
    intro U s _ hs ho; rw [← internal_boundary_sum _ _ _ _ hs]; exact h.2.2 U s hs ho
  · intro h; refine ⟨h.1,h.2.1,?_⟩
    intro U s hs ho
    have hU : ∃ v, U v = true := by
      by_contra! hempty
      have hu : U = fun _ => false := funext fun v => by simpa using hempty v
      subst U
      have he (e : EdgeClass G) : s e = false := by
        cases hb : s e
        · rfl
        · have ht := hs e hb; simp [edgeCrosses] at ht
      simp [shoreCapacity, selectedVertices, selectedMultiplicity, he] at ho
    rw [internal_boundary_sum _ _ _ _ hs]; exact h.2.2 U s hU hs ho

end Paper2Math.Radial
