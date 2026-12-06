import Paper2.WholeClassDomain

/-!
Actual radial blossom slacks, their exact residual scaling, the degree-slack
decomposition, and nonnegative rational and cleared-integer capacities.
-/

namespace Paper2.WholeClass

open scoped Rat

def slack {n : Nat} (G : CompactInstance n) (p : Pair G) (t : Rat) : Rat :=
  (((shoreCapacity G p.1 + selectedQ G p)/2 : Nat) : Rat) -
    ((internalMultiplicity G.support p.1 + selectedQ G p : Nat) : Rat)/t

def degreeSlack {n : Nat} (G : CompactInstance n) (t : Rat) (v : Fin n) : Rat :=
  (G.capacity v : Rat) - (vertexDegree G.support v : Rat)/t

def unselectedQ {n : Nat} (G : CompactInstance n) (p : Pair G) : Nat :=
  (((List.finRange G.support.length).filter
    fun i => edgeCrosses p.1 (edgeAt G i) && !(p.2 i)).map
    fun i => (edgeAt G i).multiplicity).sum

def unselectedCostSum {n : Nat} (G : CompactInstance n) (p : Pair G) (t : Rat) : Rat :=
  (((List.finRange G.support.length).filter
    fun i => edgeCrosses p.1 (edgeAt G i) && !(p.2 i)).map
    fun i => ((edgeAt G i).multiplicity : Rat)/t).sum

def selectedCostSum {n : Nat} (G : CompactInstance n) (p : Pair G) (t : Rat) : Rat :=
  (((List.finRange G.support.length).filter p.2).map
    fun i => ((edgeAt G i).multiplicity : Rat) - ((edgeAt G i).multiplicity : Rat)/t).sum

theorem odd_floor_identity {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : OddPair G p) :
    2*(((shoreCapacity G p.1 + selectedQ G p)/2 : Nat) : Int) = B G p := by
  have hodd := hp.2.2
  have hs := shore_capacity_pos G p.1 hp.1
  unfold B
  omega

theorem slack_residual_identity {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : OddPair G p) (t : Rat) (ht : 0 < t) :
    2*t*slack G p t = t*(B G p : Rat) - (A G p : Rat) := by
  have hf := congrArg (fun (z : Int) => (z : Rat)) (odd_floor_identity G p hp)
  simp only [Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast] at hf
  have hi := Rat.inv_mul_cancel t (Rat.ne_of_gt ht)
  unfold slack A
  simp only [Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_add, Rat.intCast_natCast,
    Rat.natCast_add, Rat.div_def]
  grind

theorem zero_pair_slack {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : WZero G p) (t : Rat) (ht : 0 < t) : slack G p t = 0 := by
  have he := slack_residual_identity G p hp.1 t ht
  have hz := zero_pair_numerator G p hp
  rw [hp.2, hz.1] at he
  have h2t : (2:Rat)*t ≠ 0 := by have := Rat.ne_of_gt ht; grind
  have hi := Rat.inv_mul_cancel ((2:Rat)*t) h2t
  have hm := congrArg (fun r : Rat => ((2:Rat)*t)⁻¹*r) he
  simp only [Rat.intCast_zero, Rat.mul_zero] at hm
  rw [← Rat.mul_assoc, hi, Rat.one_mul] at hm
  grind

theorem boundary_partition {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : BoundarySelected G p) :
    unselectedQ G p + selectedQ G p = boundaryMultiplicity G.support p.1 := by
  have hh (is : List (Fin G.support.length)) :
      ((is.filter fun i => edgeCrosses p.1 (edgeAt G i) && !(p.2 i)).map
        fun i => (edgeAt G i).multiplicity).sum +
      ((is.filter p.2).map fun i => (edgeAt G i).multiplicity).sum =
      ((is.filter fun i => edgeCrosses p.1 (edgeAt G i)).map
        fun i => (edgeAt G i).multiplicity).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      cases hf : p.2 i <;> cases hc : edgeCrosses p.1 (edgeAt G i) <;>
        simp [hf, hc] <;> (try omega)
      exact False.elim (by have := hp i hf; simp [hc] at this)
  have hb := sum_boundary_capacities G.support p.1
  unfold boundaryCapacities at hb
  rw [← boundary_index_map] at hb
  simp only [List.map_map, Function.comp_def] at hb
  exact (hh _).trans hb

private theorem nat_weight_div_sum {α : Type} (xs : List α) (w : α → Nat) (t : Rat) :
    (xs.map fun x => (w x : Rat)/t).sum = ((xs.map w).sum : Rat)/t := by
  induction xs with
  | nil => simp [Rat.div_def]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Rat.natCast_add]
    rw [ih]
    simp only [Rat.div_def]
    grind

private theorem nat_weight_sub_div_sum {α : Type} (xs : List α)
    (a b : α → Nat) (t : Rat) :
    (xs.map fun x => (a x : Rat)-(b x : Rat)/t).sum =
      ((xs.map a).sum : Rat)-((xs.map b).sum : Rat)/t := by
  induction xs with
  | nil => simp [Rat.div_def]; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Rat.natCast_add]
    rw [ih]
    simp only [Rat.div_def]
    grind

theorem degree_slack_sum {n : Nat} (G : CompactInstance n) (U : Shore n) (t : Rat) :
    ((selectedVertices U).map (degreeSlack G t)).sum =
      (shoreCapacity G U : Rat)-(shoreDegreeSum G.support U : Rat)/t := by
  exact nat_weight_sub_div_sum (selectedVertices U) G.capacity (vertexDegree G.support) t

theorem unselected_cost_sum {n : Nat} (G : CompactInstance n) (p : Pair G) (t : Rat) :
    unselectedCostSum G p t = (unselectedQ G p : Rat)/t :=
  nat_weight_div_sum _ _ t

theorem selected_cost_sum {n : Nat} (G : CompactInstance n) (p : Pair G) (t : Rat) :
    selectedCostSum G p t = (selectedQ G p : Rat)-(selectedQ G p : Rat)/t :=
  nat_weight_sub_div_sum _ _ _ t

/-- The three literal sums in the manuscript's degree-slack formula. -/
theorem degree_slack_form {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : OddPair G p) (t : Rat) :
    2*slack G p t = ((selectedVertices p.1).map (degreeSlack G t)).sum +
      unselectedCostSum G p t + selectedCostSum G p t - 1 := by
  rw [degree_slack_sum, unselected_cost_sum, selected_cost_sum]
  have hf := congrArg (fun (z : Int) => (z : Rat)) (odd_floor_identity G p hp)
  simp only [Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast] at hf
  have hd := congrArg (fun (z : Nat) => (z : Rat)) (shore_degree_identity G.support p.1)
  have hb := congrArg (fun (z : Nat) => (z : Rat)) (boundary_partition G p hp.2.1)
  simp only [Rat.natCast_add, Rat.natCast_mul] at hd hb
  unfold B at hf
  simp only [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one] at hf
  unfold slack
  simp only [Rat.natCast_add, Rat.div_def]
  grind

theorem radial_degree_slack_nonnegative {n : Nat} (G : CompactInstance n)
    (t : Rat) (ht : 0 < t) (hD : degreeBound G ≤ t) (v : Fin n) :
    0 ≤ degreeSlack G t v := by
  have hd := vertex_degree_le_bound_capacity G v
  have hm := Rat.mul_le_mul_of_nonneg_right hD (Rat.natCast_nonneg (a := G.capacity v))
  have hdiv : (vertexDegree G.support v : Rat)/t ≤ (G.capacity v : Rat) := by
    apply Rat.le_of_mul_le_mul_right (c := t) ?_ ht
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ht)]
    have hh := Rat.le_trans hd hm
    simpa only [Rat.mul_comm] using hh
  exact (Rat.le_iff_sub_nonneg _ _).mp hdiv

theorem radial_unselected_cost_nonnegative (q : Nat) (t : Rat) (ht : 0 < t) :
    0 ≤ (q : Rat)/t := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr ht))

theorem radial_selected_cost_nonnegative (q : Nat) (t : Rat) (ht : 1 ≤ t) :
    0 ≤ (q : Rat)-(q : Rat)/t := by
  have ht0 : 0 < t := by grind
  have hm := Rat.mul_le_mul_of_nonneg_right ht (Rat.natCast_nonneg (a := q))
  have hdiv : (q : Rat)/t ≤ (q : Rat) := by
    apply Rat.le_of_mul_le_mul_right (c := t) ?_ ht0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ht0)]
    simpa only [Rat.one_mul, Rat.mul_one, Rat.mul_comm] using hm
  exact (Rat.le_iff_sub_nonneg _ _).mp hdiv

/-- Every summand used by the radial cut construction is nonnegative at its
required degree-feasible queries. -/
theorem radial_costs_nonnegative {n : Nat} (G : CompactInstance n) (ha : Active G)
    (t : Rat) (hD : degreeBound G ≤ t) :
    (∀ v, 0 ≤ degreeSlack G t v) ∧
    (∀ i : Fin G.support.length, 0 ≤ ((edgeAt G i).multiplicity : Rat)/t) ∧
    (∀ i : Fin G.support.length,
      0 ≤ ((edgeAt G i).multiplicity : Rat)-((edgeAt G i).multiplicity : Rat)/t) := by
  have h1 : 1 ≤ t := Rat.le_trans (active_degree_bound_ge_one G ha) hD
  have ht : 0 < t := by grind
  exact ⟨radial_degree_slack_nonnegative G t ht hD,
    fun i => radial_unselected_cost_nonnegative _ t ht,
    fun i => radial_selected_cost_nonnegative _ t h1⟩

def clearedDegreeCost {n : Nat} (G : CompactInstance n) (mu nu : Int) (v : Fin n) : Int :=
  mu*(G.capacity v : Int)-nu*(vertexDegree G.support v : Int)

def clearedUnselectedCost {n : Nat} (G : CompactInstance n) (_mu nu : Int)
    (i : Fin G.support.length) : Int := nu*((edgeAt G i).multiplicity : Int)

def clearedSelectedCost {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (i : Fin G.support.length) : Int := (mu-nu)*((edgeAt G i).multiplicity : Int)

theorem cleared_costs_nonnegative {n : Nat} (G : CompactInstance n) (ha : Active G)
    (mu nu : Int) (hnu : 0 < nu) (hD : degreeBound G ≤ mu /. nu) :
    (∀ v, 0 ≤ clearedDegreeCost G mu nu v) ∧
    (∀ i, 0 ≤ clearedUnselectedCost G mu nu i) ∧
    (∀ i, 0 ≤ clearedSelectedCost G mu nu i) := by
  have h1 : (1:Rat) ≤ mu /. nu := Rat.le_trans (active_degree_bound_ge_one G ha) hD
  have hmunu := (positive_fractions_le_iff 1 mu 1 nu (by decide) hnu).mp h1
  have hdiff : 0 ≤ mu-nu := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hh := Rat.le_trans (vertex_degree_ratio_le_bound G v) hD
    have hf : 0 < (G.capacity v : Int) := by have := G.capacity_pos v; omega
    have hc := (positive_fractions_le_iff (vertexDegree G.support v : Int) mu
      (G.capacity v : Int) nu hf hnu).mp hh
    unfold clearedDegreeCost
    grind
  · intro i
    exact Int.mul_nonneg (by omega) (by omega)
  · intro i
    exact Int.mul_nonneg hdiff (by omega)

def clearedSlackSum {n : Nat} (G : CompactInstance n) (p : Pair G) (mu nu : Int) : Int :=
  ((selectedVertices p.1).map (clearedDegreeCost G mu nu)).sum +
    (((List.finRange G.support.length).filter
      fun i => edgeCrosses p.1 (edgeAt G i) && !(p.2 i)).map
      (clearedUnselectedCost G mu nu)).sum +
    (((List.finRange G.support.length).filter p.2).map (clearedSelectedCost G mu nu)).sum - mu

private theorem integer_weight_mul_sum {α : Type} (xs : List α) (w : α → Nat) (a : Int) :
    (xs.map fun x => a*(w x : Int)).sum = a*((xs.map w).sum : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    rw [ih]
    grind

private theorem integer_weight_linear_sum {α : Type} (xs : List α)
    (a b : α → Nat) (mu nu : Int) :
    (xs.map fun x => mu*(a x : Int)-nu*(b x : Int)).sum =
      mu*((xs.map a).sum : Int)-nu*((xs.map b).sum : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    rw [ih]
    grind

/-- The finite integer edge/vertex costs used by blossom separation reconstruct
exactly the unreduced residual mu*B−nu*A, with constant offset −mu. -/
theorem cleared_slack_sum_identity {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : BoundarySelected G p) (mu nu : Int) :
    clearedSlackSum G p mu nu = mu*B G p - nu*A G p := by
  unfold clearedSlackSum clearedDegreeCost clearedUnselectedCost clearedSelectedCost
  rw [integer_weight_linear_sum, integer_weight_mul_sum, integer_weight_mul_sum]
  change mu*(shoreCapacity G p.1 : Int)-nu*(shoreDegreeSum G.support p.1 : Int) +
    nu*(unselectedQ G p : Int)+(mu-nu)*(selectedQ G p : Int)-mu = _
  have hd : (shoreDegreeSum G.support p.1 : Int) =
      2*(internalMultiplicity G.support p.1 : Int)+(boundaryMultiplicity G.support p.1 : Int) := by
    have := shore_degree_identity G.support p.1
    omega
  have hb : (unselectedQ G p : Int)+(selectedQ G p : Int) =
      (boundaryMultiplicity G.support p.1 : Int) := by
    have := boundary_partition G p hp
    omega
  rw [hd, ← hb]
  unfold A B
  grind

end Paper2.WholeClass
