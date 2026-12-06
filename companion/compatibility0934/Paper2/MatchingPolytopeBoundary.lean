import Paper2.FractionalWitnesses
import Paper2.ExpandedIndexNormalization

/-!
The genuine remaining matching-polytope boundary.

This module defines convex combinations of actual copy f-matchings and the
actual edge-box, vertex, and floor-set-pair inequalities. It proves that the
uniform vector at the candidate index satisfies those inequalities, and that
a convex decomposition gives a fractional coloring after scaling.

`MatchingPolytopeSufficiency G` is an ordinary proposition passed explicitly
as a hypothesis. It is not an axiom and is not proved here. Thus no theorem
below asserts that the external matching-polytope result has been verified.
The coefficients here are rational; real-coefficient equivalence is separate.
-/
namespace Paper2

/-- Weighted mass of a concrete copy subset. -/
def copyMass {n : Nat} (es : List (SupportEdge n)) (x : GraphCopy es → Rat)
    (S : GraphCopySelection es) : Rat :=
  (((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).map x).sum

/-- A finite convex mixture of actual f-matchings with the specified marginals. -/
def IsMatchingMixture {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (x : GraphCopy es → Rat) (w : FractionalColoringWeights es) : Prop :=
  (∀ p ∈ w, 0≤p.2 ∧ IsFMatching es f p.1) ∧ coloringTotal w=1 ∧
    ∀ c, copyCoverage es w c=x c

def InMatchingConvexHull {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (x : GraphCopy es → Rat) : Prop :=
  ∃ w, IsMatchingMixture es f x w

/-- Edmonds' full f-matching inequalities on distinguishable edge copies. -/
def MatchingPolytopeConstraints {n : Nat} (G : CompactInstance n)
    (x : GraphCopy G.support → Rat) : Prop :=
  (∀ c, 0≤x c ∧ x c≤1) ∧
  (∀ v, copyMass G.support x (copyIncident G.support v)≤(G.capacity v : Rat)) ∧
  ∀ U, ∀ F : ExpandedBoundarySelection G.support U,
    copyMass G.support x (pairCopySet G.support U F) ≤
      ((shoreCapacity G U+expandedBoundaryCount G.support U F)/2 : Nat)

/-- The unproved imported direction: the listed inequalities suffice for a
rational convex decomposition into actual f-matchings. -/
def MatchingPolytopeSufficiency {n : Nat} (G : CompactInstance n) : Prop :=
  ∀ x, MatchingPolytopeConstraints G x → InMatchingConvexHull G.support G.capacity x

def uniformCopyVector {n : Nat} (es : List (SupportEdge n)) (t : Rat) : GraphCopy es → Rat :=
  fun _ => t⁻¹

private theorem sum_constant_polytope {α : Type} (xs : List α) (a : Rat) :
    (xs.map (fun _ => a)).sum = (xs.length : Rat)*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Rat.natCast_add]
    grind

private theorem sum_mul_polytope {α : Type} (xs : List α) (f : α → Rat) (a : Rat) :
    (xs.map (fun x => a*f x)).sum = a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem uniform_copy_mass {n : Nat} (es : List (SupportEdge n)) (t : Rat)
    (S : GraphCopySelection es) :
    copyMass es (uniformCopyVector es t) S=(copySetSize es S : Rat)*t⁻¹ := by
  unfold copyMass uniformCopyVector copySetSize
  exact sum_constant_polytope _ _

/-- The small-total inequalities do not disappear when Gamma omits their
zero denominator: their actual copy set is empty. -/
theorem pair_copy_set_small_total {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U)
    (ht : shoreCapacity G U+expandedBoundaryCount G.support U F<2) :
    copySetSize G.support (pairCopySet G.support U F)=0 := by
  classical
  by_cases hU : shoreNonempty U
  · have hp := shore_capacity_pos G U hU
    have hs : shoreCapacity G U=1 := by omega
    have hx : expandedBoundaryCount G.support U F=0 := by omega
    rw [pair_copy_set_size,internal_multiplicity_zero_of_capacity_one G U hs,hx]
  · have hu : ∀ v, U v=false := by
      intro v
      cases hv : U v
      · rfl
      · exact False.elim (hU ⟨v,hv⟩)
    have hp : pairCopySet G.support U F=(fun _ => false) := by
      funext c
      have hc := global_boundary_selection_crosses G.support U F c
      have hf : globalBoundarySelection G.support U F c=false := by
        cases h : globalBoundarySelection G.support U F c
        · rfl
        · have hb := hc h
          simp [edgeCrosses,hu] at hb
      simp [pairCopySet,edgeIsInternal,hu,hf]
    simp [copySetSize,hp]

/-- All pair constraints, including empty shores and small totals, hold for
the uniform point whenever t dominates the expanded Gamma parameter. -/
theorem uniform_pair_constraint {n : Nat} (G : CompactInstance n) (t : Rat)
    (ht : 0<t) (hGamma : expandedFloorGamma G≤t)
    (U : Shore n) (F : ExpandedBoundarySelection G.support U) :
    copyMass G.support (uniformCopyVector G.support t) (pairCopySet G.support U F) ≤
      ((shoreCapacity G U+expandedBoundaryCount G.support U F)/2 : Nat) := by
  rw [uniform_copy_mass]
  by_cases hsmall : shoreCapacity G U+expandedBoundaryCount G.support U F<2
  · rw [pair_copy_set_small_total G U F hsmall]
    change (0 : Rat)*t⁻¹≤_
    rw [Rat.zero_mul]
    exact Rat.natCast_nonneg
  · have hU : shoreNonempty U := by
      apply Classical.byContradiction
      intro hno
      have hu : ∀ v, U v=false := by
        intro v
        cases hv : U v
        · rfl
        · exact False.elim (hno ⟨v,hv⟩)
      have hvs : (List.finRange n).filter U=[] :=
        List.filter_eq_nil_iff.mpr (fun v _ => by simp [hu])
      have hs : shoreCapacity G U=0 := by simp [shoreCapacity,selectedVertices,hvs]
      have hf : globalBoundarySelection G.support U F=(fun _ => false) := by
        funext c
        have hc := global_boundary_selection_crosses G.support U F c
        cases h : globalBoundarySelection G.support U F c
        · rfl
        · have hb := hc h
          simp [edgeCrosses,hu] at hb
      have hx : expandedBoundaryCount G.support U F=0 := by
        rw [expanded_boundary_count_global_cardinality]
        simp [selectedUnitCopies,hf]
      omega
    have hlarge : 2≤(shoreCapacity G U : Int)+(expandedBoundaryCount G.support U F : Int) := by omega
    have hpair := Rat.le_trans (expanded_floor_gamma_dominates G U F ⟨hU,hlarge⟩) hGamma
    have hden : 0<((shoreCapacity G U : Int)+(expandedBoundaryCount G.support U F : Int))/2 := by omega
    have hcast : ((shoreCapacity G U : Int)+(expandedBoundaryCount G.support U F : Int))/2 =
        ((shoreCapacity G U+expandedBoundaryCount G.support U F)/2 : Nat) := by omega
    have hm := Rat.mul_le_mul_of_nonneg_right hpair
      (Rat.le_of_lt (Rat.intCast_pos.mpr hden))
    unfold expandedFloorPairDensity floorScalarDensity at hm
    rw [expanded_internal_count_eq,Rat.divInt_eq_div,Rat.div_mul_cancel
      (Rat.ne_of_gt (Rat.intCast_pos.mpr hden)),hcast] at hm
    simp only [Rat.intCast_add,Rat.intCast_natCast] at hm
    rw [pair_copy_set_size]
    apply Rat.le_of_mul_le_mul_right (c := t) ?_ ht
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt ht),Rat.mul_one]
    simp only [Rat.natCast_add]
    simpa only [Rat.mul_comm] using hm

/-- Feasibility of the uniform vector uses exactly the manuscript's degree
and set-pair ratios, including the per-edge upper bound supplied by t≥1. -/
theorem uniform_matching_polytope_constraints {n : Nat} (G : CompactInstance n) (t : Rat)
    (ht : 1≤t) (hD : degreeBound G≤t) (hGamma : expandedFloorGamma G≤t) :
    MatchingPolytopeConstraints G (uniformCopyVector G.support t) := by
  have hpos : 0<t := by grind
  have hne := Rat.ne_of_gt hpos
  refine ⟨?_,?_,?_⟩
  · intro c
    change 0≤t⁻¹ ∧ t⁻¹≤1
    refine ⟨Rat.le_of_lt (Rat.inv_pos.mpr hpos),?_⟩
    apply Rat.le_of_mul_le_mul_right (c := t) ?_ hpos
    simpa only [Rat.inv_mul_cancel _ hne,Rat.one_mul] using ht
  · intro v
    rw [uniform_copy_mass,copy_incident_count]
    have hd := vertex_degree_le_bound_capacity G v
    have hm := Rat.mul_le_mul_of_nonneg_right hD (Rat.natCast_nonneg (a := G.capacity v))
    apply Rat.le_of_mul_le_mul_right (c := t) ?_ hpos
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ hne,Rat.mul_one]
    have hh := Rat.le_trans hd hm
    simpa only [Rat.mul_comm] using hh
  · exact uniform_pair_constraint G t hpos hGamma

/-- Scale every weight in a finite matching mixture. -/
def scaleColoringWeights {n : Nat} {es : List (SupportEdge n)}
    (a : Rat) (w : FractionalColoringWeights es) : FractionalColoringWeights es :=
  w.map fun p => (p.1,a*p.2)

theorem coloring_total_scale {n : Nat} (es : List (SupportEdge n))
    (a : Rat) (w : FractionalColoringWeights es) :
    coloringTotal (scaleColoringWeights a w)=a*coloringTotal w := by
  unfold coloringTotal scaleColoringWeights
  rw [List.map_map]
  exact sum_mul_polytope w Prod.snd a

theorem copy_coverage_scale {n : Nat} (es : List (SupportEdge n))
    (a : Rat) (w : FractionalColoringWeights es) (c : GraphCopy es) :
    copyCoverage es (scaleColoringWeights a w) c=a*copyCoverage es w c := by
  unfold copyCoverage scaleColoringWeights
  rw [List.map_map]
  have hf (p : GraphCopySelection es × Rat) :
      (if p.1 c then a*p.2 else 0)=a*(if p.1 c then p.2 else 0) := by
    cases p.1 c <;> simp
  change (w.map (fun p => if p.1 c then a*p.2 else 0)).sum = _
  rw [funext hf,sum_mul_polytope]

/-- Scaling a uniform convex decomposition produces a genuine fractional
coloring with exactly the proposed total, not merely a formal ratio. -/
theorem uniform_matching_mixture_gives_cover {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (t : Rat) (ht : 0<t) (w : FractionalColoringWeights es)
    (hw : IsMatchingMixture es f (uniformCopyVector es t) w) :
    IsFractionalColoring es f (scaleColoringWeights t w) ∧
      coloringTotal (scaleColoringWeights t w)=t := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨Rat.mul_nonneg (Rat.le_of_lt ht) (hw.1 q hq).1,(hw.1 q hq).2⟩
  · intro c
    rw [copy_coverage_scale,hw.2.2 c]
    change 1≤t*t⁻¹
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt ht)]
    exact Rat.le_refl
  · rw [coloring_total_scale,hw.2.1,Rat.mul_one]

/-- Only the genuine convex-hull sufficiency theorem remains as an explicit
hypothesis. All specialization, scaling and covering semantics are proved. -/
theorem candidate_cover_of_matching_polytope {n : Nat} (G : CompactInstance n)
    (ha : Active G) (hpoly : MatchingPolytopeSufficiency G) :
    ∃ w : FractionalColoringWeights G.support,
      IsFractionalColoring G.support G.capacity w ∧
      coloringTotal w=max (degreeBound G) (expandedFloorGamma G) := by
  let t := max (degreeBound G) (expandedFloorGamma G)
  have ht : 1≤t := by have := active_degree_bound_ge_one G ha; grind
  have hD : degreeBound G≤t := by grind
  have hGamma : expandedFloorGamma G≤t := by grind
  obtain ⟨w,hw⟩ := hpoly (uniformCopyVector G.support t)
    (uniform_matching_polytope_constraints G t ht hD hGamma)
  exact ⟨scaleColoringWeights t w,uniform_matching_mixture_gives_cover G.support G.capacity t
    (by grind) w hw⟩

end Paper2
