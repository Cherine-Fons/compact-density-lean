import Paper2.DegreeSums
import Paper2.FixedShoreTheorem

/-!
The active-regime empty-family characterization.

The proof derives the absence of singleton witnesses only when every capacity
and degree is one. In that residual case n = 2Q, and for Q >= 2 the first three
vertices give an admissible shore with selected total zero. This alternative
existence proof avoids assuming a matching decomposition. No operation bound is
asserted by these semantic theorems.
-/

namespace Paper2

/-- A singleton shore with the supplied vertex. -/
def singletonShore {n : Nat} (v : Fin n) : Shore n := fun w => decide (w = v)

private theorem filter_eq_singleton_of_nodup {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (a : α) (ha : a ∈ xs) :
    xs.filter (fun w => decide (w = a)) = [a] := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hnd
    by_cases hx : x = a
    · subst x
      have he : xs.filter (fun w => decide (w = a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro w hw
        simp only [decide_eq_true_eq]
        intro hwa
        exact hn.1 (hwa ▸ hw)
      simp [he]
    · have hat : a ∈ xs := by simpa [hx, Ne.symm hx] using ha
      simp [hx, ih hn.2 hat]

theorem singleton_selected_vertices {n : Nat} (v : Fin n) :
    selectedVertices (singletonShore v) = [v] := by
  exact filter_eq_singleton_of_nodup (List.finRange n)
    (List.nodup_finRange n) v (List.mem_finRange v)

theorem singleton_shore_nonempty {n : Nat} (v : Fin n) :
    shoreNonempty (singletonShore v) := by
  exact ⟨v, by simp [singletonShore]⟩

theorem singleton_shore_capacity {n : Nat} (G : CompactInstance n) (v : Fin n) :
    shoreCapacity G (singletonShore v) = G.capacity v := by
  simp [shoreCapacity, singleton_selected_vertices]

theorem singleton_shore_degree {n : Nat} (es : List (SupportEdge n)) (v : Fin n) :
    shoreDegreeSum es (singletonShore v) = vertexDegree es v := by
  simp [shoreDegreeSum, singleton_selected_vertices]

theorem singleton_internal_multiplicity {n : Nat}
    (es : List (SupportEdge n)) (v : Fin n) :
    internalMultiplicity es (singletonShore v) = 0 := by
  induction es with
  | nil => simp [internalMultiplicity]
  | cons e es ih =>
    have hne := supportEdge_ne e
    have he : edgeIsInternal (singletonShore v) e = false := by
      simp only [edgeIsInternal, singletonShore, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      by_cases hu : e.u = v
      · exact Or.inr (fun hv => hne (hu.trans hv.symm))
      · exact Or.inl hu
    change edgeInternalCount (singletonShore v) e + internalMultiplicity es (singletonShore v) = 0
    rw [ih]
    simp [edgeInternalCount, he]

theorem singleton_boundary_degree {n : Nat}
    (es : List (SupportEdge n)) (v : Fin n) :
    boundaryMultiplicity es (singletonShore v) = vertexDegree es v := by
  have h := shore_degree_identity es (singletonShore v)
  rw [singleton_shore_degree, singleton_internal_multiplicity] at h
  omega

/-- Internal and boundary multiplicities occupy disjoint support classes. -/
theorem internal_plus_boundary_le_total {n : Nat}
    (es : List (SupportEdge n)) (U : Shore n) :
    internalMultiplicity es U + boundaryMultiplicity es U ≤ totalMultiplicity es := by
  induction es with
  | nil => simp [internalMultiplicity, boundaryMultiplicity, totalMultiplicity]
  | cons e es ih =>
    have he : edgeInternalCount U e + edgeBoundaryCount U e ≤ e.multiplicity := by
      cases hu : U e.u <;> cases hv : U e.v <;>
        simp [edgeInternalCount, edgeBoundaryCount, edgeIsInternal, edgeCrosses, hu, hv]
    simp only [internalMultiplicity, boundaryMultiplicity, totalMultiplicity,
      List.map_cons, List.sum_cons] at *
    omega

theorem total_multiplicity_zero_iff {n : Nat} (es : List (SupportEdge n)) :
    totalMultiplicity es = 0 ↔ es = [] := by
  cases es with
  | nil => simp [totalMultiplicity]
  | cons e es =>
    have hp := e.multiplicity_pos
    simp only [totalMultiplicity, List.map_cons, List.sum_cons]
    constructor
    · intro hz
      omega
    · intro hz
      cases hz

theorem total_multiplicity_pos {n : Nat} (G : CompactInstance n) :
    0 < totalMultiplicity G.support := by
  have hn : totalMultiplicity G.support ≠ 0 := by
    intro hz
    exact G.support_nonempty ((total_multiplicity_zero_iff G.support).mp hz)
  omega

/-- An admissible pair under the active condition requires at least two copies. -/
theorem active_admissible_total_ge_two {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (U : Shore n) (ys : List Int)
    (hy : CompactAdmissible G U ys) : 2 ≤ totalMultiplicity G.support := by
  have hs := active_shore_capacity_le_internal_boundary G hactive U
  have ht := internal_plus_boundary_le_total G.support U
  have hf := fixed_shore_selection_scalar_feasible hy.2
  unfold scalarFeasible at hf
  omega

/-- Any scalar-feasible total gives an actual compact admissible selection. -/
theorem compact_selection_of_scalar_feasible {n : Nat} (G : CompactInstance n)
    (U : Shore n) (hU : shoreNonempty U) (x : Int)
    (hx : scalarFeasible (shoreCapacity G U : Int)
      (boundaryMultiplicity G.support U : Int) x) :
    ∃ ys, CompactAdmissible G U ys ∧ ys.sum = x := by
  obtain ⟨ys, hy, ht⟩ := scalar_feasible_has_fixed_shore_selection G.support U
    (shoreCapacity G U : Int) x hx
  exact ⟨ys, ⟨hU, hy⟩, ht⟩

/-- If no singleton shore is feasible, active capacities and degrees are all one. -/
theorem active_no_singleton_implies_unit_degrees {n : Nat} (G : CompactInstance n)
    (hactive : Active G)
    (hno : ∀ v ys, ¬ CompactAdmissible G (singletonShore v) ys) :
    ∀ v, G.capacity v = 1 ∧ vertexDegree G.support v = 1 := by
  intro v
  have hp := G.capacity_pos v
  have hd := hactive v
  have hreject (x : Int)
      (hx : scalarFeasible (G.capacity v : Int) (vertexDegree G.support v : Int) x) :
      False := by
    have hs : scalarFeasible (shoreCapacity G (singletonShore v) : Int)
        (boundaryMultiplicity G.support (singletonShore v) : Int) x := by
      simpa [singleton_shore_capacity, singleton_boundary_degree] using hx
    obtain ⟨ys, hy, _⟩ := compact_selection_of_scalar_feasible G
      (singletonShore v) (singleton_shore_nonempty v) x hs
    exact hno v ys hy
  have hodd : (G.capacity v : Int) % 2 = 1 := by
    by_cases hn : (G.capacity v : Int) % 2 = 1
    · exact hn
    apply False.elim
    apply hreject 1
    unfold scalarFeasible
    omega
  have hf : G.capacity v = 1 := by
    by_cases hn : G.capacity v = 1
    · exact hn
    apply False.elim
    apply hreject 0
    unfold scalarFeasible
    omega
  have hvd : vertexDegree G.support v = 1 := by
    by_cases hn : vertexDegree G.support v = 1
    · exact hn
    apply False.elim
    apply hreject 2
    unfold scalarFeasible
    omega
  exact ⟨hf, hvd⟩

/-- The shore consisting of the first k vertices in the fixed input order. -/
def firstVerticesShore (n k : Nat) : Shore n := fun v => decide (v.val < k)

private theorem selected_first_vertices_length (n k : Nat) :
    (selectedVertices (firstVerticesShore n k)).length = min n k := by
  induction n generalizing k with
  | zero => simp [selectedVertices]
  | succ n ih =>
    cases k with
    | zero => simp [selectedVertices, firstVerticesShore]
    | succ k =>
      simp only [selectedVertices, List.finRange_succ, List.filter_cons,
        firstVerticesShore, Fin.val_zero, Nat.zero_lt_succ, decide_true,
        ite_true, List.filter_map, Function.comp_def, Fin.val_succ,
        Nat.succ_lt_succ_iff, List.length_cons, List.length_map]
      change (selectedVertices (firstVerticesShore n k)).length + 1 = _
      rw [ih]
      omega

private theorem sum_map_ones {α : Type} (xs : List α) (f : α → Nat)
    (hf : ∀ x, f x = 1) : (xs.map f).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]
    omega

/-- Unit degrees imply n = 2Q by the whole-shore degree identity. -/
theorem unit_degrees_vertex_count {n : Nat} (G : CompactInstance n)
    (hdeg : ∀ v, vertexDegree G.support v = 1) :
    n = 2 * totalMultiplicity G.support := by
  have hs : shoreDegreeSum G.support (wholeShore n) = n := by
    unfold shoreDegreeSum
    rw [sum_map_ones _ _ hdeg]
    change ((List.finRange n).filter (fun _ => true)).length = n
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
    exact List.length_finRange
  have hd := whole_shore_degree_sum G.support
  omega

/-- With unit capacities, the first three vertices give a capacity-three shore. -/
theorem first_three_capacity {n : Nat} (G : CompactInstance n)
    (hn : 3 ≤ n) (hcap : ∀ v, G.capacity v = 1) :
    shoreCapacity G (firstVerticesShore n 3) = 3 := by
  unfold shoreCapacity
  rw [sum_map_ones _ _ hcap, selected_first_vertices_length]
  omega

theorem first_three_nonempty {n : Nat} (hn : 3 ≤ n) :
    shoreNonempty (firstVerticesShore n 3) := by
  exact ⟨⟨0, by omega⟩, by simp [firstVerticesShore]⟩

/-- In the residual unit-capacity/unit-degree case, the first three vertices
supply a genuine compact admissible pair with selected boundary total zero. -/
theorem unit_degrees_admissible_exists {n : Nat} (G : CompactInstance n)
    (hcap : ∀ v, G.capacity v = 1)
    (hdeg : ∀ v, vertexDegree G.support v = 1)
    (hQ : 2 ≤ totalMultiplicity G.support) :
    ∃ ys, CompactAdmissible G (firstVerticesShore n 3) ys ∧ ys.sum = 0 := by
  have hn := unit_degrees_vertex_count G hdeg
  have hn3 : 3 ≤ n := by omega
  apply compact_selection_of_scalar_feasible G (firstVerticesShore n 3)
    (first_three_nonempty hn3) 0
  rw [first_three_capacity G hn3 hcap]
  unfold scalarFeasible
  omega

/-- Every active instance with at least two copies has an admissible pair. -/
theorem active_admissible_exists_of_total_ge_two {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (hQ : 2 ≤ totalMultiplicity G.support) :
    ∃ U ys, CompactAdmissible G U ys := by
  classical
  by_cases hs : ∃ v ys, CompactAdmissible G (singletonShore v) ys
  · obtain ⟨v, ys, hy⟩ := hs
    exact ⟨singletonShore v, ys, hy⟩
  · have hno : ∀ v ys, ¬ CompactAdmissible G (singletonShore v) ys := by
      intro v ys hy
      exact hs ⟨v, ys, hy⟩
    have hunit := active_no_singleton_implies_unit_degrees G hactive hno
    obtain ⟨ys, hy, _⟩ := unit_degrees_admissible_exists G
      (fun v => (hunit v).1) (fun v => (hunit v).2) hQ
    exact ⟨firstVerticesShore n 3, ys, hy⟩

/-- The manuscript's active-regime empty-family equivalence. -/
theorem active_empty_iff_total_one {n : Nat} (G : CompactInstance n)
    (hactive : Active G) :
    (¬ ∃ U ys, CompactAdmissible G U ys) ↔ totalMultiplicity G.support = 1 := by
  constructor
  · intro hempty
    have hp := total_multiplicity_pos G
    by_cases hQ : 2 ≤ totalMultiplicity G.support
    · exact False.elim (hempty (active_admissible_exists_of_total_ge_two G hactive hQ))
    · omega
  · intro hQ ⟨U, ys, hy⟩
    have hlarge := active_admissible_total_ge_two G hactive U ys hy
    omega

/-- A positive support with total multiplicity one consists of one unit edge. -/
theorem support_singleton_of_total_one {n : Nat} (G : CompactInstance n)
    (hQ : totalMultiplicity G.support = 1) :
    ∃ e : SupportEdge n, G.support = [e] ∧ e.multiplicity = 1 := by
  cases hs : G.support with
  | nil => exact False.elim (G.support_nonempty hs)
  | cons e es =>
    have he := e.multiplicity_pos
    have hsum : e.multiplicity + totalMultiplicity es = 1 := by
      simpa [hs, totalMultiplicity] using hQ
    have ht : totalMultiplicity es = 0 := by omega
    have hes : es = [] := (total_multiplicity_zero_iff es).mp ht
    subst es
    exact ⟨e, rfl, by omega⟩

/-- The active exceptional instance has exactly the edge endpoints, both with
capacity one. No connectedness assumption or matching theorem is used. -/
theorem active_total_one_structure {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (hQ : totalMultiplicity G.support = 1) :
    ∃ e : SupportEdge n, G.support = [e] ∧ e.multiplicity = 1 ∧
      G.capacity e.u = 1 ∧ G.capacity e.v = 1 ∧
      ∀ w : Fin n, w = e.u ∨ w = e.v := by
  obtain ⟨e, hs, he⟩ := support_singleton_of_total_one G hQ
  have hu := hactive e.u
  have hv := hactive e.v
  have hpu := G.capacity_pos e.u
  have hpv := G.capacity_pos e.v
  simp [hs, vertexDegree, he] at hu hv
  refine ⟨e, hs, he, by omega, by omega, ?_⟩
  intro w
  by_cases hw : w = e.u ∨ w = e.v
  · exact hw
  · have hp := G.capacity_pos w
    have hd := hactive w
    have hew : ¬ (e.u = w ∨ e.v = w) := by
      intro hx
      exact hw (hx.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    simp [hs, vertexDegree, hew] at hd
    omega

/-- A decidable singleton test using its least possible admissible total. -/
def singletonSeedGood {n : Nat} (G : CompactInstance n) (v : Fin n) : Bool :=
  let s : Int := G.capacity v
  let b : Int := vertexDegree G.support v
  let x := lowerEndpoint s
  decide (0 ≤ x ∧ x ≤ b ∧ (s + x) % 2 = 1 ∧ 3 ≤ s + x)

theorem singleton_seed_good_iff {n : Nat} (G : CompactInstance n) (v : Fin n) :
    singletonSeedGood G v = true ↔ ∃ ys, CompactAdmissible G (singletonShore v) ys := by
  have heq : singletonSeedGood G v = true ↔
      scalarFeasible (G.capacity v : Int) (vertexDegree G.support v : Int)
        (lowerEndpoint (G.capacity v : Int)) := by
    simp [singletonSeedGood, scalarFeasible]
  rw [heq]
  constructor
  · intro hx
    have hx' : scalarFeasible (shoreCapacity G (singletonShore v) : Int)
        (boundaryMultiplicity G.support (singletonShore v) : Int)
        (lowerEndpoint (G.capacity v : Int)) := by
      simpa [singleton_shore_capacity, singleton_boundary_degree] using hx
    obtain ⟨ys, hy, _⟩ := compact_selection_of_scalar_feasible G
      (singletonShore v) (singleton_shore_nonempty v) _ hx'
    exact ⟨ys, hy⟩
  · intro ⟨ys, hy⟩
    have hf := fixed_shore_selection_scalar_feasible hy.2
    have hp := G.capacity_pos v
    have hf' : scalarFeasible (G.capacity v : Int)
        (vertexDegree G.support v : Int) ys.sum := by
      simpa [singleton_shore_capacity, singleton_boundary_degree] using hf
    exact lower_endpoint_feasible (by omega) hf'

/-- Deterministic initial-shore selection: scan vertices, then use the first
three in the residual matching case. The None case is the Q=1 check.
This definition is executable; no cached-degree implementation or cost model
is claimed here. -/
def initialFeasibleShore {n : Nat} (G : CompactInstance n) : Option (Shore n) :=
  if totalMultiplicity G.support = 1 then none else
    match (List.finRange n).find? (singletonSeedGood G) with
    | some v => some (singletonShore v)
    | none => some (firstVerticesShore n 3)

theorem initial_feasible_shore_none_iff {n : Nat} (G : CompactInstance n) :
    initialFeasibleShore G = none ↔ totalMultiplicity G.support = 1 := by
  unfold initialFeasibleShore
  split
  · rename_i hQ
    simp [hQ]
  · rename_i hQ
    split <;> simp [hQ]

/-- Every shore returned by the concrete scan is feasible under Active. -/
theorem initial_feasible_shore_correct {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (U : Shore n) (hU : initialFeasibleShore G = some U) :
    ∃ ys, CompactAdmissible G U ys := by
  unfold initialFeasibleShore at hU
  split at hU
  · cases hU
  · rename_i hQ
    split at hU
    · rename_i v hv
      cases hU
      exact (singleton_seed_good_iff G v).mp (List.find?_some hv)
    · rename_i hn
      cases hU
      have hno : ∀ v ys, ¬ CompactAdmissible G (singletonShore v) ys := by
        intro v ys hy
        have hfalse := (List.find?_eq_none.mp hn) v (List.mem_finRange v)
        exact hfalse ((singleton_seed_good_iff G v).mpr ⟨ys, hy⟩)
      have hu := active_no_singleton_implies_unit_degrees G hactive hno
      have hp := total_multiplicity_pos G
      have hQ2 : 2 ≤ totalMultiplicity G.support := by omega
      obtain ⟨ys, hy, _⟩ := unit_degrees_admissible_exists G
        (fun v => (hu v).1) (fun v => (hu v).2) hQ2
      exact ⟨ys, hy⟩

/-- The scan reports None precisely for the actual empty family in the active regime. -/
theorem initial_feasible_shore_empty_iff {n : Nat} (G : CompactInstance n)
    (hactive : Active G) :
    initialFeasibleShore G = none ↔ ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [initial_feasible_shore_none_iff, active_empty_iff_total_one G hactive]

/-- Any active nonempty family yields a concrete successful scan result. -/
theorem initial_feasible_shore_exists {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U, initialFeasibleShore G = some U ∧ ∃ ys, CompactAdmissible G U ys := by
  cases hs : initialFeasibleShore G with
  | none => exact False.elim ((initial_feasible_shore_empty_iff G hactive).mp hs hne)
  | some U => exact ⟨U, rfl, initial_feasible_shore_correct G hactive U hs⟩

end Paper2
