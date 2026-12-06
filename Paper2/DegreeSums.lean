import Paper2.ShoreCapacity

/-!
The vertex-degree sum on a shore and its edgewise interpretation.

This module closes the degree-count identity using the actual finite vertex
enumeration. It also records that the full vertex set is a permitted shore:
its boundary is empty and all support multiplicities count internally in full.
No binary encoding or operation-count theorem is asserted here.
-/

namespace Paper2

/-- The manuscript's d_q(U), defined as a sum of vertex degrees. -/
def shoreDegreeSum {n : Nat} (es : List (SupportEdge n)) (U : Shore n) : Nat :=
  ((selectedVertices U).map (vertexDegree es)).sum

/-- The full vertex set, with no proper-shore restriction. -/
def wholeShore (n : Nat) : Shore n := fun _ => true

def totalMultiplicity {n : Nat} (es : List (SupportEdge n)) : Nat :=
  (es.map SupportEdge.multiplicity).sum

private theorem sum_map_zero_nat {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih

private theorem sum_map_add_nat {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_indicator_of_nodup {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (a : α) (q : Nat) :
    (xs.map (fun w => if a = w then q else 0)).sum = if a ∈ xs then q else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hnd
    by_cases hax : a = x
    · subst a
      simp [ih hn.2, hn.1]
    · simp [hax, ih hn.2]

private theorem sum_edge_degree_on_selected {n : Nat}
    (U : Shore n) (e : SupportEdge n) :
    ((selectedVertices U).map
      (fun w => if e.u = w ∨ e.v = w then e.multiplicity else 0)).sum =
      edgeShoreIncidence U e := by
  have hnd : (selectedVertices U).Nodup :=
    List.Pairwise.filter U (List.nodup_finRange n)
  have hsplit (w : Fin n) :
      (if e.u = w ∨ e.v = w then e.multiplicity else 0) =
      (if e.u = w then e.multiplicity else 0) +
        (if e.v = w then e.multiplicity else 0) := by
    have hne := supportEdge_ne e
    by_cases hu : e.u = w <;> by_cases hv : e.v = w <;> simp [hu, hv] at *
  have hf : (fun w => if e.u = w ∨ e.v = w then e.multiplicity else 0) =
      (fun w => (if e.u = w then e.multiplicity else 0) +
        (if e.v = w then e.multiplicity else 0)) := funext hsplit
  rw [hf]
  rw [sum_map_add_nat,
    sum_indicator_of_nodup _ hnd e.u e.multiplicity,
    sum_indicator_of_nodup _ hnd e.v e.multiplicity]
  simp only [mem_selectedVertices]
  rfl

/-- Summing the vertex degrees of the selected vertices counts each selected
endpoint of each support edge once. -/
theorem shore_degree_sum_eq_incidence {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) :
    shoreDegreeSum es U = shoreIncidence es U := by
  induction es with
  | nil =>
    have hnil : vertexDegree ([] : List (SupportEdge n)) = (fun _ => 0) := by
      funext w
      simp [vertexDegree]
    simp [shoreDegreeSum, hnil, shoreIncidence, sum_map_zero_nat]
  | cons e es ih =>
    have hdeg (w : Fin n) : vertexDegree (e :: es) w =
        (if e.u = w ∨ e.v = w then e.multiplicity else 0) + vertexDegree es w := by
      simp [vertexDegree]
    unfold shoreDegreeSum
    rw [funext hdeg]
    rw [sum_map_add_nat, sum_edge_degree_on_selected]
    change edgeShoreIncidence U e + shoreDegreeSum es U = _
    rw [ih]
    simp [shoreIncidence]

/-- The manuscript's degree-count identity, with d_q(U) genuinely defined by
the sum of vertex degrees over the shore. -/
theorem shore_degree_identity {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) :
    shoreDegreeSum es U =
      2 * internalMultiplicity es U + boundaryMultiplicity es U := by
  rw [shore_degree_sum_eq_incidence, shore_incidence_identity]

private theorem sum_map_le_nat {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, f y ≤ g y := by
      intro y hy
      exact h y (by simp [hy])
    have hs := ih ht
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The active hypothesis may be summed over every shore, including the full one. -/
theorem active_shore_capacity_le_degree {n : Nat}
    (G : CompactInstance n) (hactive : Active G) (U : Shore n) :
    shoreCapacity G U ≤ shoreDegreeSum G.support U := by
  exact sum_map_le_nat (selectedVertices U) G.capacity (vertexDegree G.support)
    (fun v _ => hactive v)

theorem active_shore_capacity_le_internal_boundary {n : Nat}
    (G : CompactInstance n) (hactive : Active G) (U : Shore n) :
    shoreCapacity G U ≤
      2 * internalMultiplicity G.support U + boundaryMultiplicity G.support U := by
  rw [← shore_degree_identity]
  exact active_shore_capacity_le_degree G hactive U

theorem whole_shore_boundary_edges {n : Nat} (es : List (SupportEdge n)) :
    boundaryEdges es (wholeShore n) = [] := by
  simp [boundaryEdges, edgeCrosses, wholeShore]

/-- A valid compact instance has a nonempty full shore because it has a support edge. -/
theorem whole_shore_nonempty {n : Nat} (G : CompactInstance n) :
    shoreNonempty (wholeShore n) := by
  cases hs : G.support with
  | nil => exact False.elim (G.support_nonempty hs)
  | cons e es => exact ⟨e.u, rfl⟩

theorem whole_shore_boundary_multiplicity {n : Nat} (es : List (SupportEdge n)) :
    boundaryMultiplicity es (wholeShore n) = 0 := by
  induction es with
  | nil => simp [boundaryMultiplicity]
  | cons e es ih =>
    simp only [boundaryMultiplicity, List.map_cons, List.sum_cons] at *
    simp [edgeBoundaryCount, edgeCrosses, wholeShore, ih]

theorem whole_shore_internal_multiplicity {n : Nat} (es : List (SupportEdge n)) :
    internalMultiplicity es (wholeShore n) = totalMultiplicity es := by
  induction es with
  | nil => simp [internalMultiplicity, totalMultiplicity]
  | cons e es ih =>
    simp only [internalMultiplicity, totalMultiplicity, List.map_cons, List.sum_cons] at *
    simp [edgeInternalCount, edgeIsInternal, wholeShore, ih]

theorem whole_shore_degree_sum {n : Nat} (es : List (SupportEdge n)) :
    shoreDegreeSum es (wholeShore n) = 2 * totalMultiplicity es := by
  rw [shore_degree_identity, whole_shore_internal_multiplicity,
    whole_shore_boundary_multiplicity]
  omega

end Paper2
