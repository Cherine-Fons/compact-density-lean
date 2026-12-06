import Paper2.BoundaryCounts

/-!
Finite ordered support records and their shore counts.

The executable representation fixes vertices as `Fin n` and enumerates support
edges in a list. Each record has distinct canonically oriented endpoints and a
positive multiplicity. `CompactInstance` also excludes duplicate endpoint pairs
and requires positive vertex capacities. The active hypothesis is separate.

The proved degree-count identity here is initially phrased using edgewise shore
incidence. Its identification with the sum of vertex degrees over a shore is a
separate obligation. This module does not define or optimize the density.
-/

namespace Paper2

/-- A canonically oriented support edge representing separately selectable copies. -/
structure SupportEdge (n : Nat) where
  u : Fin n
  v : Fin n
  oriented : u.val < v.val
  multiplicity : Nat
  multiplicity_pos : 0 < multiplicity

/-- An input shore, represented by its characteristic function. -/
abbrev Shore (n : Nat) := Fin n → Bool

/-- The supplied support order is retained; no two records have the same ends. -/
structure CompactInstance (n : Nat) where
  support : List (SupportEdge n)
  support_nonempty : support ≠ []
  support_simple : (support.map fun e => (e.u, e.v)).Nodup
  capacity : Fin n → Nat
  capacity_pos : ∀ v, 0 < capacity v

def edgeIsInternal {n : Nat} (U : Shore n) (e : SupportEdge n) : Bool :=
  U e.u && U e.v

def edgeCrosses {n : Nat} (U : Shore n) (e : SupportEdge n) : Bool :=
  xor (U e.u) (U e.v)

def edgeInternalCount {n : Nat} (U : Shore n) (e : SupportEdge n) : Nat :=
  if edgeIsInternal U e then e.multiplicity else 0

def edgeBoundaryCount {n : Nat} (U : Shore n) (e : SupportEdge n) : Nat :=
  if edgeCrosses U e then e.multiplicity else 0

/-- Each endpoint in the shore contributes the edge's multiplicity once. -/
def edgeShoreIncidence {n : Nat} (U : Shore n) (e : SupportEdge n) : Nat :=
  (if U e.u then e.multiplicity else 0) +
    (if U e.v then e.multiplicity else 0)

def internalMultiplicity {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) : Nat :=
  (es.map (edgeInternalCount U)).sum

def boundaryMultiplicity {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) : Nat :=
  (es.map (edgeBoundaryCount U)).sum

def shoreIncidence {n : Nat} (es : List (SupportEdge n)) (U : Shore n) : Nat :=
  (es.map (edgeShoreIncidence U)).sum

def vertexDegree {n : Nat} (es : List (SupportEdge n)) (w : Fin n) : Nat :=
  (es.map fun e => if e.u = w ∨ e.v = w then e.multiplicity else 0).sum

def Active {n : Nat} (G : CompactInstance n) : Prop :=
  ∀ v, G.capacity v ≤ vertexDegree G.support v

/-- The actual list of crossing support records, in the supplied order. -/
def boundaryEdges {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) : List (SupportEdge n) :=
  es.filter (edgeCrosses U)

/-- One capacity per crossing record; repeated unit copies are not expanded. -/
def boundaryCapacities {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) : List Nat :=
  (boundaryEdges es U).map SupportEdge.multiplicity

/-- A boundary count list has one entry per crossing record and respects its multiplicity. -/
def GraphBoundaryCounts {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (ys : List Nat) : Prop :=
  BoundaryBounds ys (boundaryCapacities es U)

private theorem boundaryBounds_length {ys qs : List Nat}
    (h : BoundaryBounds ys qs) : ys.length = qs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.length_cons] using congrArg Nat.succ ih

/-- There is exactly one count coordinate for every crossing support record. -/
theorem graph_boundary_counts_length {n : Nat} {es : List (SupportEdge n)}
    {U : Shore n} {ys : List Nat} (h : GraphBoundaryCounts es U ys) :
    ys.length = (boundaryEdges es U).length := by
  have hl := boundaryBounds_length h
  simpa only [boundaryCapacities, List.length_map] using hl

theorem supportEdge_ne {n : Nat} (e : SupportEdge n) : e.u ≠ e.v := by
  intro h
  have hval : e.u.val = e.v.val := congrArg Fin.val h
  have := e.oriented
  omega

/-- The per-edge degree identity is the four-case endpoint membership identity. -/
theorem edge_shore_incidence_identity {n : Nat} (U : Shore n) (e : SupportEdge n) :
    edgeShoreIncidence U e = 2 * edgeInternalCount U e + edgeBoundaryCount U e := by
  cases hu : U e.u <;> cases hv : U e.v <;>
    simp [edgeShoreIncidence, edgeInternalCount, edgeBoundaryCount,
      edgeIsInternal, edgeCrosses, hu, hv] <;> omega

/-- Edgewise incidence equals twice the internal multiplicity plus the boundary multiplicity. -/
theorem shore_incidence_identity {n : Nat} (es : List (SupportEdge n)) (U : Shore n) :
    shoreIncidence es U = 2 * internalMultiplicity es U + boundaryMultiplicity es U := by
  induction es with
  | nil => simp [shoreIncidence, internalMultiplicity, boundaryMultiplicity]
  | cons e es ih =>
    have he := edge_shore_incidence_identity U e
    simp only [shoreIncidence, internalMultiplicity, boundaryMultiplicity,
      List.map_cons, List.sum_cons] at *
    omega

/-- Summing the capacities of the actual crossing records gives the boundary multiplicity. -/
theorem sum_boundary_capacities {n : Nat} (es : List (SupportEdge n)) (U : Shore n) :
    (boundaryCapacities es U).sum = boundaryMultiplicity es U := by
  induction es with
  | nil => simp [boundaryCapacities, boundaryEdges, boundaryMultiplicity]
  | cons e es ih =>
    cases he : edgeCrosses U e <;>
      simp [boundaryCapacities, boundaryEdges, boundaryMultiplicity,
        edgeBoundaryCount, he] at * <;> omega

/-- The list of crossing capacities realizes exactly the interval of boundary totals. -/
theorem graph_boundary_total_realizable_iff {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) (t : Nat) :
    t ≤ boundaryMultiplicity es U ↔
      ∃ ys : List Nat, GraphBoundaryCounts es U ys ∧ ys.sum = t := by
  rw [← sum_boundary_capacities es U]
  exact boundary_count_realizable_iff (boundaryCapacities es U) t

/-- The existing greedy allocator is a concrete realization of every feasible boundary total. -/
theorem fill_graph_boundary_counts {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) (t : Nat)
    (ht : t ≤ boundaryMultiplicity es U) :
    GraphBoundaryCounts es U (fillBoundaryCounts (boundaryCapacities es U) t) ∧
      (fillBoundaryCounts (boundaryCapacities es U) t).sum = t := by
  constructor
  · exact fillBoundaryCounts_bounded (boundaryCapacities es U) t
  · rw [sum_fillBoundaryCounts, sum_boundary_capacities]
    exact Nat.min_eq_left ht

end Paper2
