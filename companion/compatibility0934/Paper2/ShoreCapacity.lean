import Paper2.CompactGraph

/-!
Positive shore capacities and the singleton condition used by endpoint H2.

The shore is enumerated by filtering all `Fin n` vertices. Positivity of the
input capacities makes the capacity sum dominate the number of selected
vertices. Consequently a shore of capacity one has at most one selected
vertex, so no loopless support edge can be internal to it.
-/

namespace Paper2

def selectedVertices {n : Nat} (U : Shore n) : List (Fin n) :=
  (List.finRange n).filter U

def shoreCapacity {n : Nat} (G : CompactInstance n) (U : Shore n) : Nat :=
  ((selectedVertices U).map G.capacity).sum

def shoreNonempty {n : Nat} (U : Shore n) : Prop :=
  ∃ v : Fin n, U v = true

theorem mem_selectedVertices {n : Nat} (U : Shore n) (v : Fin n) :
    v ∈ selectedVertices U ↔ U v = true := by
  simp [selectedVertices]

private theorem length_le_capacity_sum {n : Nat} (G : CompactInstance n)
    (vs : List (Fin n)) : vs.length ≤ (vs.map G.capacity).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hp := G.capacity_pos v
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Positive vertex capacities dominate the number of vertices in the shore. -/
theorem selected_vertices_length_le_capacity {n : Nat}
    (G : CompactInstance n) (U : Shore n) :
    (selectedVertices U).length ≤ shoreCapacity G U := by
  exact length_le_capacity_sum G (selectedVertices U)

/-- Every nonempty shore has positive capacity. -/
theorem shore_capacity_pos {n : Nat} (G : CompactInstance n) (U : Shore n)
    (hne : shoreNonempty U) : 0 < shoreCapacity G U := by
  obtain ⟨v, hv⟩ := hne
  have hmem : v ∈ selectedVertices U := (mem_selectedVertices U v).2 hv
  have hmap : G.capacity v ∈ (selectedVertices U).map G.capacity :=
    List.mem_map.mpr ⟨v, hmem, rfl⟩
  exact List.sum_pos_iff_exists_pos_nat.mpr ⟨G.capacity v, hmap, G.capacity_pos v⟩

private theorem mem_eq_of_length_le_one {α : Type} {xs : List α}
    (hlen : xs.length ≤ 1) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  cases xs with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      exact ha.trans hb.symm
    | cons y ys =>
      simp only [List.length_cons] at hlen
      omega

/-- A shore with total capacity one contains at most one vertex. -/
theorem shore_capacity_one_unique {n : Nat} (G : CompactInstance n) (U : Shore n)
    (hs : shoreCapacity G U = 1) {a b : Fin n}
    (ha : U a = true) (hb : U b = true) : a = b := by
  have hlen := selected_vertices_length_le_capacity G U
  rw [hs] at hlen
  exact mem_eq_of_length_le_one hlen
    ((mem_selectedVertices U a).2 ha) ((mem_selectedVertices U b).2 hb)

/-- The capacity-one shore cannot contain both endpoints of a support edge. -/
theorem edge_not_internal_of_capacity_one {n : Nat}
    (G : CompactInstance n) (U : Shore n) (hs : shoreCapacity G U = 1)
    (e : SupportEdge n) : edgeIsInternal U e = false := by
  cases hu : U e.u <;> cases hv : U e.v
  · simp [edgeIsInternal, hu, hv]
  · simp [edgeIsInternal, hu, hv]
  · simp [edgeIsInternal, hu, hv]
  · exact False.elim ((supportEdge_ne e) (shore_capacity_one_unique G U hs hu hv))

/-- The graph premise needed by H2: capacity one forces internal multiplicity zero. -/
theorem internal_multiplicity_zero_of_capacity_one {n : Nat}
    (G : CompactInstance n) (U : Shore n) (hs : shoreCapacity G U = 1) :
    internalMultiplicity G.support U = 0 := by
  have hedge (e : SupportEdge n) : edgeInternalCount U e = 0 := by
    simp [edgeInternalCount, edge_not_internal_of_capacity_one G U hs e]
  have hlist (es : List (SupportEdge n)) : internalMultiplicity es U = 0 := by
    induction es with
    | nil => simp [internalMultiplicity]
    | cons e es ih =>
      simp only [internalMultiplicity, List.map_cons, List.sum_cons] at *
      rw [hedge, ih]
  exact hlist G.support

end Paper2
