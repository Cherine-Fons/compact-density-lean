import Paper2.FractionalColoring
import Paper2.FractionalDegree

/-! Finite double-counting lower bounds for genuine fractional copy covers. -/
namespace Paper2

private theorem sum_map_add_cover {α : Type} (xs : List α) (f g : α → Rat) :
    (xs.map (fun x => f x+g x)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; grind
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind

private theorem sum_map_le_cover {α : Type} (xs : List α) (f g : α → Rat)
    (h : ∀ x ∈ xs, f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    grind

private theorem sum_map_constant_cover {α : Type} (xs : List α) (a : Rat) :
    (xs.map (fun _ => a)).sum = (xs.length : Rat)*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Rat.natCast_add]
    grind

private theorem sum_indicator_cover {α : Type} (xs : List α) (p : α → Bool) (a : Rat) :
    (xs.map (fun x => if p x then a else 0)).sum = ((xs.filter p).length : Rat)*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;>
      simp [hp,ih,Rat.natCast_add] <;> grind

private theorem sum_map_mul_cover {α : Type} (xs : List α) (f : α → Rat) (a : Rat) :
    (xs.map (fun x => a*f x)).sum = a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind

def matchingIntersectionSize {n : Nat} (es : List (SupportEdge n))
    (M S : GraphCopySelection es) : Nat := copySetSize es (fun c => M c && S c)

def weightedIntersectionMass {n : Nat} (es : List (SupportEdge n))
    (w : FractionalColoringWeights es) (S : GraphCopySelection es) : Rat :=
  (w.map fun p => (matchingIntersectionSize es p.1 S : Rat)*p.2).sum

/-- Sum copy coverage over a concrete edge subset and interchange the two
finite sums. This is actual copy cardinality, with no LP duality assumption. -/
theorem coverage_intersection_identity {n : Nat} (es : List (SupportEdge n))
    (w : FractionalColoringWeights es) (S : GraphCopySelection es) :
    (((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).map
      (copyCoverage es w)).sum = weightedIntersectionMass es w S := by
  induction w with
  | nil =>
    change (((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).map
      (fun _ => (0 : Rat))).sum = 0
    rw [sum_map_constant_cover]
    simp
  | cons p w ih =>
    change (((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).map
      (fun c => (if p.1 c then p.2 else 0)+copyCoverage es w c)).sum = _
    rw [sum_map_add_cover,sum_indicator_cover,ih]
    have hc : (((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).filter p.1).length =
        matchingIntersectionSize es p.1 S := by
      simp [List.filter_filter,matchingIntersectionSize,copySetSize,Bool.and_comm]
    rw [hc]
    rfl

/-- Every covered edge in S contributes at least one unit of weighted mass. -/
theorem copy_subset_covered_mass {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (w : FractionalColoringWeights es) (hw : IsFractionalColoring es f w)
    (S : GraphCopySelection es) :
    (copySetSize es S : Rat) ≤ weightedIntersectionMass es w S := by
  have h := sum_map_le_cover ((allUnitCopies (es.map SupportEdge.multiplicity)).filter S)
    (fun _ => (1 : Rat)) (copyCoverage es w) (fun c _ => hw.2 c)
  rw [sum_map_constant_cover,coverage_intersection_identity] at h
  simpa [copySetSize] using h

/-- A common cardinality cap on all selected matching intersections yields a
lower-bound certificate against every actual fractional coloring. -/
theorem fractional_cover_subset_bound {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (w : FractionalColoringWeights es) (hw : IsFractionalColoring es f w)
    (S : GraphCopySelection es) (k : Nat)
    (hk : ∀ M, IsFMatching es f M → matchingIntersectionSize es M S ≤ k) :
    (copySetSize es S : Rat) ≤ (k : Rat)*coloringTotal w := by
  have lower := copy_subset_covered_mass es f w hw S
  have upper := sum_map_le_cover w
    (fun p => (matchingIntersectionSize es p.1 S : Rat)*p.2)
    (fun p => (k : Rat)*p.2) (by
      intro p hp
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (hk p.1 (hw.1 p hp).2))
        (hw.1 p hp).1)
  rw [sum_map_mul_cover] at upper
  exact Rat.le_trans lower upper

theorem fractional_coloring_vertex_bound {n : Nat} (G : CompactInstance n)
    (w : FractionalColoringWeights G.support) (hw : IsFractionalColoring G.support G.capacity w)
    (v : Fin n) : vertexDegreeRatio G v ≤ coloringTotal w := by
  have hb := fractional_cover_subset_bound G.support G.capacity w hw
    (copyIncident G.support v) (G.capacity v) (fun M hM => hM v)
  rw [copy_incident_count] at hb
  unfold vertexDegreeRatio
  rw [Rat.divInt_eq_div]
  simp only [Rat.intCast_natCast]
  apply Rat.le_of_mul_le_mul_right (c := (G.capacity v : Rat)) ?_
    (Rat.natCast_pos.mpr (G.capacity_pos v))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (G.capacity_pos v)))]
  simpa only [Rat.mul_comm] using hb

theorem fractional_coloring_degree_bound {n : Nat} (G : CompactInstance n)
    (w : FractionalColoringWeights G.support) (hw : IsFractionalColoring G.support G.capacity w) :
    degreeBound G ≤ coloringTotal w := by
  obtain ⟨v,hv⟩ := degree_bound_attained G
  rw [← hv]
  exact fractional_coloring_vertex_bound G w hw v

end Paper2
