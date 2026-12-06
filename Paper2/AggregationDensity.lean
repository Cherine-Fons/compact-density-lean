import Paper2.AggregationCore
import Paper2.GlobalDensity

/-!
The raw support multigraph has its own counts and admissibility semantics.
The concrete normalization returns a canonical CompactInstance, preserves
all graph sums, and provides executable transfers of integer boundary vectors.
-/

namespace Paper2.Aggregation

structure RawInstance (n : Nat) where
  support : List (RawEdge n)
  support_nonempty : support ≠ []
  capacity : Fin n → Nat
  capacity_pos : ∀ v, 0 < capacity v

def normalize {n : Nat} (G : RawInstance n) : CompactInstance n where
  support := aggregate G.support
  support_nonempty := aggregate_nonempty G.support G.support_nonempty
  support_simple := aggregate_simple G.support
  capacity := G.capacity
  capacity_pos := G.capacity_pos

def rawInternal {n : Nat} (es : List (RawEdge n)) (U : Shore n) : Nat :=
  (es.map fun e => if U e.u && U e.v then e.multiplicity else 0).sum

def rawBoundary {n : Nat} (es : List (RawEdge n)) (U : Shore n) : Nat :=
  (es.map fun e => if xor (U e.u) (U e.v) then e.multiplicity else 0).sum

def rawDegree {n : Nat} (es : List (RawEdge n)) (v : Fin n) : Nat :=
  (es.map fun e => if e.u = v ∨ e.v = v then e.multiplicity else 0).sum

def rawBoundaryCapacities {n : Nat} (es : List (RawEdge n)) (U : Shore n) : List Int :=
  ((es.filter fun e => xor (U e.u) (U e.v)).map fun e => (e.multiplicity : Int))

def rawCapacity {n : Nat} (G : RawInstance n) (U : Shore n) : Nat :=
  ((selectedVertices U).map G.capacity).sum

def RawAdmissible {n : Nat} (G : RawInstance n) (U : Shore n) (ys : List Int) : Prop :=
  shoreNonempty U ∧ IntegerBoundaryBounds ys (rawBoundaryCapacities G.support U) ∧
    ((rawCapacity G U : Int) + ys.sum) % 2 = 1 ∧
    3 ≤ (rawCapacity G U : Int) + ys.sum

def rawPairDensity {n : Nat} (G : RawInstance n) (U : Shore n) (ys : List Int) : Rat :=
  scalarDensity (rawCapacity G U : Int) (rawInternal G.support U : Int) ys.sum

theorem orient_internal {n : Nat} (e : RawEdge n) (U : Shore n) :
    edgeInternalCount U (orient e) = if U e.u && U e.v then e.multiplicity else 0 := by
  unfold orient
  split <;> cases hu : U e.u <;> cases hv : U e.v <;>
    simp [edgeInternalCount, edgeIsInternal, hu, hv]

theorem orient_crosses {n : Nat} (e : RawEdge n) (U : Shore n) :
    edgeCrosses U (orient e) = xor (U e.u) (U e.v) := by
  unfold orient
  split <;> cases hu : U e.u <;> cases hv : U e.v <;> simp [edgeCrosses, hu, hv]

theorem orient_multiplicity {n : Nat} (e : RawEdge n) :
    (orient e).multiplicity = e.multiplicity := by unfold orient; split <;> rfl

theorem orient_incident {n : Nat} (e : RawEdge n) (v : Fin n) :
    ((orient e).u = v ∨ (orient e).v = v) ↔ (e.u = v ∨ e.v = v) := by
  unfold orient
  split <;> simp [or_comm]

theorem oriented_internal {n : Nat} (es : List (RawEdge n)) (U : Shore n) :
    internalMultiplicity (es.map orient) U = rawInternal es U := by
  simp only [internalMultiplicity, rawInternal, List.map_map]
  congr 1
  exact List.map_congr_left (fun e _ => orient_internal e U)

theorem oriented_boundary {n : Nat} (es : List (RawEdge n)) (U : Shore n) :
    boundaryMultiplicity (es.map orient) U = rawBoundary es U := by
  simp only [boundaryMultiplicity, rawBoundary, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [edgeBoundaryCount, orient_crosses, orient_multiplicity]

theorem oriented_degree {n : Nat} (es : List (RawEdge n)) (v : Fin n) :
    vertexDegree (es.map orient) v = rawDegree es v := by
  simp only [vertexDegree, rawDegree, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [orient_incident, orient_multiplicity, Function.comp_apply]

theorem oriented_boundary_capacities {n : Nat} (es : List (RawEdge n)) (U : Shore n) :
    graphIntegerCapacities (es.map orient) U = rawBoundaryCapacities es U := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases hc : xor (U e.u) (U e.v) <;>
      simp [graphIntegerCapacities, boundaryCapacities, boundaryEdges,
        rawBoundaryCapacities, orient_crosses, orient_multiplicity, hc] at * <;> exact ih

private theorem internal_weighted {n : Nat} (es : List (SupportEdge n)) (U : Shore n) :
    weightedSum (fun u v => if U u && U v then 1 else 0) es = internalMultiplicity es U := by
  unfold weightedSum internalMultiplicity
  congr 1
  apply List.map_congr_left
  intro e _
  cases hu : U e.u <;> cases hv : U e.v <;> simp [edgeInternalCount, edgeIsInternal, hu, hv]

private theorem boundary_weighted {n : Nat} (es : List (SupportEdge n)) (U : Shore n) :
    weightedSum (fun u v => if xor (U u) (U v) then 1 else 0) es = boundaryMultiplicity es U := by
  unfold weightedSum boundaryMultiplicity
  congr 1
  apply List.map_congr_left
  intro e _
  cases hu : U e.u <;> cases hv : U e.v <;> simp [edgeBoundaryCount, edgeCrosses, hu, hv]

private theorem degree_weighted {n : Nat} (es : List (SupportEdge n)) (v : Fin n) :
    weightedSum (fun u w => if u = v ∨ w = v then 1 else 0) es = vertexDegree es v := by
  unfold weightedSum vertexDegree
  congr 1
  apply List.map_congr_left
  intro e _
  by_cases h : e.u = v ∨ e.v = v <;> simp [h]

theorem aggregate_internal {n : Nat} (es : List (RawEdge n)) (U : Shore n) :
    internalMultiplicity (aggregate es) U = rawInternal es U := by
  rw [← internal_weighted, aggregate_weighted_sum, internal_weighted, oriented_internal]

theorem aggregate_boundary {n : Nat} (es : List (RawEdge n)) (U : Shore n) :
    boundaryMultiplicity (aggregate es) U = rawBoundary es U := by
  rw [← boundary_weighted, aggregate_weighted_sum, boundary_weighted, oriented_boundary]

theorem aggregate_degree {n : Nat} (es : List (RawEdge n)) (v : Fin n) :
    vertexDegree (aggregate es) v = rawDegree es v := by
  rw [← degree_weighted, aggregate_weighted_sum, degree_weighted, oriented_degree]

theorem normalize_active_iff {n : Nat} (G : RawInstance n) :
    Active (normalize G) ↔ ∀ v, G.capacity v ≤ rawDegree G.support v := by
  simp only [Active, normalize, aggregate_degree]

theorem raw_selection_iff_oriented {n : Nat} (G : RawInstance n) (U : Shore n)
    (ys : List Int) : RawAdmissible G U ys ↔
      shoreNonempty U ∧ FixedShoreSelection (G.support.map orient) U (rawCapacity G U : Int) ys := by
  simp only [RawAdmissible, FixedShoreSelection, GraphIntegerBoundaryCounts,
    oriented_boundary_capacities]

theorem raw_selection_total_iff {n : Nat} (G : RawInstance n) (U : Shore n) (t : Int) :
    (∃ ys, RawAdmissible G U ys ∧ ys.sum = t) ↔
      shoreNonempty U ∧ scalarFeasible (rawCapacity G U : Int) (rawBoundary G.support U : Int) t := by
  constructor
  · rintro ⟨ys, hy, rfl⟩
    have hh := (raw_selection_iff_oriented G U ys).mp hy
    exact ⟨hh.1, by simpa only [oriented_boundary] using fixed_shore_selection_scalar_feasible hh.2⟩
  · rintro ⟨hU, ht⟩
    have hh : scalarFeasible (rawCapacity G U : Int)
        (boundaryMultiplicity (G.support.map orient) U : Int) t := by
      simpa only [oriented_boundary] using ht
    obtain ⟨ys, hys, hs⟩ := scalar_feasible_has_fixed_shore_selection _ U _ t hh
    exact ⟨ys, (raw_selection_iff_oriented G U ys).mpr ⟨hU, hys⟩, hs⟩

/-- The forward vector transfer is the proved bounded allocator on the merged support. -/
def toCanonicalCounts {n : Nat} (G : RawInstance n) (U : Shore n) (ys : List Int) : List Int :=
  fillIntegerBoundaryCounts (graphIntegerCapacities (normalize G).support U) ys.sum

/-- The reverse vector transfer allocates the total among the original raw records. -/
def toRawCounts {n : Nat} (G : RawInstance n) (U : Shore n) (ys : List Int) : List Int :=
  fillIntegerBoundaryCounts (rawBoundaryCapacities G.support U) ys.sum

theorem raw_to_canonical {n : Nat} (G : RawInstance n) (U : Shore n) (ys : List Int)
    (hy : RawAdmissible G U ys) :
    CompactAdmissible (normalize G) U (toCanonicalCounts G U ys) ∧
    (toCanonicalCounts G U ys).sum = ys.sum ∧
    compactPairDensity (normalize G) U (toCanonicalCounts G U ys) = rawPairDensity G U ys := by
  have ht := (raw_selection_total_iff G U ys.sum).mp ⟨ys, hy, rfl⟩
  have hb : ys.sum ≤ (boundaryMultiplicity (normalize G).support U : Int) := by
    simpa only [normalize, aggregate_boundary] using ht.2.2.1
  have hfill := fill_graph_integer_boundary_counts (normalize G).support U ys.sum ht.2.1 hb
  change GraphIntegerBoundaryCounts (normalize G).support U (toCanonicalCounts G U ys) ∧
    (toCanonicalCounts G U ys).sum = ys.sum at hfill
  refine ⟨⟨ht.1, hfill.1, ?_, ?_⟩, hfill.2, ?_⟩
  · change ((rawCapacity G U : Int) + (toCanonicalCounts G U ys).sum) % 2 = 1
    rw [hfill.2]; exact ht.2.2.2.1
  · change 3 ≤ (rawCapacity G U : Int) + (toCanonicalCounts G U ys).sum
    rw [hfill.2]; exact ht.2.2.2.2
  · change scalarDensity (rawCapacity G U : Int) (internalMultiplicity (aggregate G.support) U : Int)
      (toCanonicalCounts G U ys).sum = _
    rw [aggregate_internal, hfill.2]
    rfl

theorem canonical_to_raw {n : Nat} (G : RawInstance n) (U : Shore n) (ys : List Int)
    (hy : CompactAdmissible (normalize G) U ys) :
    RawAdmissible G U (toRawCounts G U ys) ∧
    (toRawCounts G U ys).sum = ys.sum ∧
    rawPairDensity G U (toRawCounts G U ys) = compactPairDensity (normalize G) U ys := by
  have ht := fixed_shore_selection_scalar_feasible hy.2
  have hb : ys.sum ≤ (boundaryMultiplicity (G.support.map orient) U : Int) := by
    simpa only [normalize, aggregate_boundary, oriented_boundary] using ht.2.1
  have hfill := fill_graph_integer_boundary_counts (G.support.map orient) U ys.sum ht.1 hb
  unfold GraphIntegerBoundaryCounts at hfill
  rw [oriented_boundary_capacities] at hfill
  change IntegerBoundaryBounds (toRawCounts G U ys) (rawBoundaryCapacities G.support U) ∧
    (toRawCounts G U ys).sum = ys.sum at hfill
  refine ⟨⟨hy.1, hfill.1, ?_, ?_⟩, hfill.2, ?_⟩
  · change ((rawCapacity G U : Int) + (toRawCounts G U ys).sum) % 2 = 1
    rw [hfill.2]; exact hy.2.2.1
  · change 3 ≤ (rawCapacity G U : Int) + (toRawCounts G U ys).sum
    rw [hfill.2]; exact hy.2.2.2
  · change scalarDensity (rawCapacity G U : Int) (rawInternal G.support U : Int)
      (toRawCounts G U ys).sum = scalarDensity _ (internalMultiplicity (aggregate G.support) U : Int) _
    rw [aggregate_internal, hfill.2]
    rfl

/-- All compact admissible boundary totals, including on the whole shore, are preserved. -/
theorem admissible_totals_preserved {n : Nat} (G : RawInstance n) (U : Shore n) (t : Int) :
    (∃ ys, RawAdmissible G U ys ∧ ys.sum = t) ↔
      ∃ zs, CompactAdmissible (normalize G) U zs ∧ zs.sum = t := by
  constructor
  · rintro ⟨ys, hy, hs⟩
    have hh := raw_to_canonical G U ys hy
    exact ⟨toCanonicalCounts G U ys, hh.1, hh.2.1.trans hs⟩
  · rintro ⟨ys, hy, hs⟩
    have hh := canonical_to_raw G U ys hy
    exact ⟨toRawCounts G U ys, hh.1, hh.2.1.trans hs⟩

/-- The entire set of attainable exact rational values is unchanged. -/
theorem ratio_values_preserved {n : Nat} (G : RawInstance n) (r : Rat) :
    (∃ U ys, RawAdmissible G U ys ∧ rawPairDensity G U ys = r) ↔
      ∃ U zs, CompactAdmissible (normalize G) U zs ∧ compactPairDensity (normalize G) U zs = r := by
  constructor
  · rintro ⟨U, ys, hy, hr⟩
    have hh := raw_to_canonical G U ys hy
    exact ⟨U, toCanonicalCounts G U ys, hh.1, hh.2.2.trans hr⟩
  · rintro ⟨U, ys, hy, hr⟩
    have hh := canonical_to_raw G U ys hy
    exact ⟨U, toRawCounts G U ys, hh.1, hh.2.2.trans hr⟩

/-- The canonical global density is exactly the empty-or-attained maximum in
the raw representation, without assuming active capacities. -/
theorem aggregation_density_certificate {n : Nat} (G : RawInstance n) :
    ((¬ ∃ U ys, RawAdmissible G U ys) → globalDensity (normalize G) = 0) ∧
    (∀ U ys, RawAdmissible G U ys → rawPairDensity G U ys ≤ globalDensity (normalize G)) ∧
    ((∃ U ys, RawAdmissible G U ys) → ∃ U ys, RawAdmissible G U ys ∧
      rawPairDensity G U ys = globalDensity (normalize G)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    apply globalDensity_of_empty
    rintro ⟨U, ys, hy⟩
    exact he ⟨U, toRawCounts G U ys, (canonical_to_raw G U ys hy).1⟩
  · intro U ys hy
    have hh := raw_to_canonical G U ys hy
    rw [← hh.2.2]
    exact globalDensity_dominates _ U _ hh.1
  · rintro ⟨U, ys, hy⟩
    obtain ⟨V, zs, hz, hr⟩ := globalDensity_attained (normalize G)
      ⟨U, toCanonicalCounts G U ys, (raw_to_canonical G U ys hy).1⟩
    have hh := canonical_to_raw G V zs hz
    exact ⟨V, toRawCounts G V zs, hh.1, hh.2.2.trans hr⟩

end Paper2.Aggregation
