import Paper2.GlobalDensity
import Paper2.FirstRatioMaximum
import Paper2.DegreeSums

/-!
The fractional maximum degree, independently defined by a finite vertex scan.
This is the degree term of the index formula, not a definition of the
fractional coloring optimum. Its later arithmetic implementation may retain
unreduced integer pairs and compare them by cross products.
-/

namespace Paper2

open scoped Rat

def vertexDegreeRatio {n : Nat} (G : CompactInstance n) (v : Fin n) : Rat :=
  (vertexDegree G.support v : Int) /. (G.capacity v : Int)

def degreeBestVertex {n : Nat} (G : CompactInstance n) : Option (Fin n) :=
  firstRatioMaximum (vertexDegreeRatio G) (List.finRange n)

def degreeBound {n : Nat} (G : CompactInstance n) : Rat :=
  match degreeBestVertex G with
  | none => 0
  | some v => vertexDegreeRatio G v

theorem degree_best_vertex_exists {n : Nat} (G : CompactInstance n) :
    ∃ v, degreeBestVertex G = some v := by
  cases h : degreeBestVertex G with
  | some v => exact ⟨v, rfl⟩
  | none =>
    have hn := (firstRatioMaximum_none_iff (vertexDegreeRatio G) (List.finRange n)).mp h
    obtain ⟨v, _⟩ := whole_shore_nonempty G
    have hv := List.mem_finRange v
    simp [hn] at hv

theorem degree_bound_of_best_vertex {n : Nat} (G : CompactInstance n)
    (v : Fin n) (hv : degreeBestVertex G = some v) :
    degreeBound G = vertexDegreeRatio G v := by
  simp [degreeBound, hv]

theorem degree_bound_attained {n : Nat} (G : CompactInstance n) :
    ∃ v, vertexDegreeRatio G v = degreeBound G := by
  obtain ⟨v, hv⟩ := degree_best_vertex_exists G
  exact ⟨v, (degree_bound_of_best_vertex G v hv).symm⟩

theorem vertex_degree_ratio_le_bound {n : Nat} (G : CompactInstance n) (v : Fin n) :
    vertexDegreeRatio G v ≤ degreeBound G := by
  obtain ⟨w, hw⟩ := degree_best_vertex_exists G
  rw [degree_bound_of_best_vertex G w hw]
  exact firstRatioMaximum_dominates (vertexDegreeRatio G) (List.finRange n) w hw v
    (List.mem_finRange v)

theorem degree_bound_le_iff {n : Nat} (G : CompactInstance n) (t : Rat) :
    degreeBound G ≤ t ↔ ∀ v, vertexDegreeRatio G v ≤ t := by
  constructor
  · intro ht v
    exact Rat.le_trans (vertex_degree_ratio_le_bound G v) ht
  · intro ht
    obtain ⟨v, hv⟩ := degree_bound_attained G
    rw [← hv]
    exact ht v

theorem vertex_degree_ratio_nonnegative {n : Nat} (G : CompactInstance n) (v : Fin n) :
    0 ≤ vertexDegreeRatio G v := by
  apply (Rat.divInt_nonneg_iff_of_pos_right (by have := G.capacity_pos v; omega)).mpr
  omega

theorem degree_bound_nonnegative {n : Nat} (G : CompactInstance n) :
    0 ≤ degreeBound G := by
  obtain ⟨v, hv⟩ := degree_bound_attained G
  rw [← hv]
  exact vertex_degree_ratio_nonnegative G v

theorem vertex_degree_ratio_positive {n : Nat} (G : CompactInstance n) (v : Fin n)
    (hd : 0 < vertexDegree G.support v) : 0 < vertexDegreeRatio G v := by
  have hf : 0 < (G.capacity v : Int) := by have := G.capacity_pos v; omega
  have hn : ¬ vertexDegreeRatio G v ≤ 0 := by
    intro h
    have hc := (positive_fractions_le_iff (vertexDegree G.support v : Int) 0
      (G.capacity v : Int) 1 hf (by decide)).mp h
    omega
  grind

theorem degree_bound_positive {n : Nat} (G : CompactInstance n) :
    0 < degreeBound G := by
  cases hs : G.support with
  | nil => exact False.elim (G.support_nonempty hs)
  | cons e es =>
    have hd : 0 < vertexDegree G.support e.u := by
      rw [hs]
      simp only [vertexDegree, List.map_cons, List.sum_cons]
      simp only [true_or, ite_true]
      have := e.multiplicity_pos
      omega
    have hp := vertex_degree_ratio_positive G e.u hd
    have hm := vertex_degree_ratio_le_bound G e.u
    grind

theorem active_vertex_degree_ratio_ge_one {n : Nat} (G : CompactInstance n)
    (ha : Active G) (v : Fin n) : 1 ≤ vertexDegreeRatio G v := by
  have hf : 0 < (G.capacity v : Int) := by have := G.capacity_pos v; omega
  change 1 /. (1 : Int) ≤ (vertexDegree G.support v : Int) /. (G.capacity v : Int)
  apply (positive_fractions_le_iff _ _ _ _ (by decide) hf).mpr
  have := ha v
  omega

theorem active_degree_bound_ge_one {n : Nat} (G : CompactInstance n) (ha : Active G) :
    1 ≤ degreeBound G := by
  obtain ⟨v, hv⟩ := degree_bound_attained G
  rw [← hv]
  exact active_vertex_degree_ratio_ge_one G ha v

theorem vertex_degree_le_bound_capacity {n : Nat} (G : CompactInstance n) (v : Fin n) :
    (vertexDegree G.support v : Rat) ≤ degreeBound G * (G.capacity v : Rat) := by
  have hp : (G.capacity v : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (G.capacity_pos v))
  have hm := Rat.mul_le_mul_of_nonneg_right (vertex_degree_ratio_le_bound G v)
    (Rat.natCast_nonneg (a := G.capacity v))
  unfold vertexDegreeRatio at hm
  rw [Rat.divInt_eq_div] at hm
  simp only [Rat.intCast_natCast, Rat.div_mul_cancel hp] at hm
  exact hm

private theorem nat_sum_le_rat_mul_sum {α : Type} (xs : List α)
    (a b : α → Nat) (D : Rat)
    (h : ∀ v ∈ xs, (a v : Rat) ≤ D * (b v : Rat)) :
    ((xs.map a).sum : Rat) ≤ D * ((xs.map b).sum : Rat) := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    have hh := h v (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, Rat.natCast_add, Rat.mul_add]
    grind

theorem shore_degree_ratio_bound {n : Nat} (G : CompactInstance n) (U : Shore n) :
    (shoreDegreeSum G.support U : Rat) ≤ degreeBound G * (shoreCapacity G U : Rat) := by
  exact nat_sum_le_rat_mul_sum (selectedVertices U) (vertexDegree G.support) G.capacity
    (degreeBound G) (fun v _ => vertex_degree_le_bound_capacity G v)

/-- The integer cross-product form is convenient for the even-total bridge. -/
theorem shore_degree_cross_bound {n : Nat} (G : CompactInstance n)
    (U : Shore n) (w : Fin n) (hw : vertexDegreeRatio G w = degreeBound G) :
    (shoreDegreeSum G.support U : Int) * (G.capacity w : Int) ≤
      (vertexDegree G.support w : Int) * (shoreCapacity G U : Int) := by
  have hf : 0 < (G.capacity w : Int) := by have := G.capacity_pos w; omega
  have hp : (G.capacity w : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (G.capacity_pos w))
  have h := Rat.mul_le_mul_of_nonneg_right (shore_degree_ratio_bound G U)
    (Rat.natCast_nonneg (a := G.capacity w))
  rw [← hw] at h
  unfold vertexDegreeRatio at h
  rw [Rat.divInt_eq_div] at h
  simp only [Rat.intCast_natCast] at h
  have he : ((vertexDegree G.support w : Rat) / (G.capacity w : Rat)) *
      (shoreCapacity G U : Rat) * (G.capacity w : Rat) =
      (vertexDegree G.support w : Rat) * (shoreCapacity G U : Rat) := by
    rw [Rat.mul_assoc, Rat.mul_comm (shoreCapacity G U : Rat), ← Rat.mul_assoc,
      Rat.div_mul_cancel hp]
  rw [he] at h
  have hc := Rat.intCast_le_intCast.mp (show
    (((shoreDegreeSum G.support U : Int) * (G.capacity w : Int) : Int) : Rat) ≤
    (((vertexDegree G.support w : Int) * (shoreCapacity G U : Int) : Int) : Rat) by
      simpa only [Rat.intCast_mul, Rat.intCast_natCast] using h)
  exact hc

end Paper2
