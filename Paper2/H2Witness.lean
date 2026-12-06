import Paper2.CachedInitialShore
import Paper2.UnitWitness

/-!
Executable global H2 scan and compact two-copy reconstruction. Positive integer
capacities make every H2 shore a singleton; looplessness identifies its boundary
multiplicity with the cached vertex degree. No active-capacity hypothesis is
needed for this exceptional family. Counts remain in support-boundary order.
-/

namespace Paper2

def H2Shore {n : Nat} (G : CompactInstance n) (U : Shore n) : Prop :=
  shoreNonempty U ∧ shoreCapacity G U = 1 ∧ 2 ≤ boundaryMultiplicity G.support U

/-- Capacity one identifies the entire shore, not merely one selected vertex. -/
theorem capacity_one_shore_singleton {n : Nat} (G : CompactInstance n) (U : Shore n)
    (hU : shoreNonempty U) (hs : shoreCapacity G U = 1) :
    ∃ v, U = singletonShore v ∧ G.capacity v = 1 := by
  obtain ⟨v, hv⟩ := hU
  have heq : U = singletonShore v := by
    funext w
    by_cases hwv : w = v
    · subst w
      simp [singletonShore, hv]
    · have hw : U w = false := by
        cases hval : U w with
        | false => rfl
        | true => exact False.elim (hwv (shore_capacity_one_unique G U hs hval hv))
      simp [singletonShore, hwv, hw]
  exact ⟨v, heq, by rw [heq, singleton_shore_capacity] at hs; exact hs⟩

/-- Exact global reduction of H2 shores to the directly scanned vertex predicate. -/
theorem h2_shore_iff_singleton {n : Nat} (G : CompactInstance n) (U : Shore n) :
    H2Shore G U ↔ ∃ v, U = singletonShore v ∧ G.capacity v = 1 ∧
      2 ≤ vertexDegree G.support v := by
  constructor
  · rintro ⟨hU, hs, hb⟩
    obtain ⟨v, heq, hf⟩ := capacity_one_shore_singleton G U hU hs
    rw [heq, singleton_boundary_degree] at hb
    exact ⟨v, heq, hf, hb⟩
  · rintro ⟨v, rfl, hf, hd⟩
    exact ⟨singleton_shore_nonempty v, (singleton_shore_capacity G v).trans hf,
      by rw [singleton_boundary_degree]; exact hd⟩

theorem h2_family_nonempty_iff {n : Nat} (G : CompactInstance n) :
    (∃ U, H2Shore G U) ↔ ∃ v, G.capacity v = 1 ∧ 2 ≤ vertexDegree G.support v := by
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨v, _, hf, hd⟩ := (h2_shore_iff_singleton G U).1 hU
    exact ⟨v, hf, hd⟩
  · rintro ⟨v, hf, hd⟩
    exact ⟨singletonShore v, (h2_shore_iff_singleton G _).2 ⟨v, rfl, hf, hd⟩⟩

/-- Constant-size per-vertex test against the precomputed degree table. -/
def h2VertexTest {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) (v : Fin n) : Bool :=
  decide (G.capacity v = 1 ∧ 2 ≤ degrees v)

def findH2VertexWithVisits {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    Option (Fin n) × Nat :=
  findFirstWithVisits (h2VertexTest G degrees) (List.finRange n)

def findH2Vertex {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) : Option (Fin n) :=
  (findH2VertexWithVisits G degrees).1

theorem find_h2_vertex_eq {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    findH2Vertex G degrees = (List.finRange n).find? (h2VertexTest G degrees) :=
  find_first_with_visits_value _ _

theorem find_h2_vertex_visits {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    (findH2VertexWithVisits G degrees).2 ≤ n := by
  have h := find_first_with_visits_bound (h2VertexTest G degrees) (List.finRange n)
  simpa only [List.length_finRange, findH2VertexWithVisits] using h

theorem find_h2_vertex_correct {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v) (v : Fin n)
    (h : findH2Vertex G degrees = some v) : H2Shore G (singletonShore v) := by
  rw [find_h2_vertex_eq] at h
  have hp := List.find?_some h
  have hf : G.capacity v = 1 ∧ 2 ≤ vertexDegree G.support v := by
    simpa only [h2VertexTest, decide_eq_true_eq, hdegrees] using hp
  exact (h2_shore_iff_singleton G _).2 ⟨v, rfl, hf⟩

/-- The actual scan returns none exactly when the H2 family is empty. -/
theorem find_h2_vertex_none_iff {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v) :
    findH2Vertex G degrees = none ↔ ¬ ∃ U, H2Shore G U := by
  rw [find_h2_vertex_eq, h2_family_nonempty_iff]
  constructor
  · intro h ⟨v, hf, hd⟩
    have hp := (List.find?_eq_none.mp h) v (List.mem_finRange v)
    simp [h2VertexTest, hf, hdegrees, hd] at hp
  · intro h
    apply List.find?_eq_none.mpr
    intro v _
    have hp : ¬ (G.capacity v = 1 ∧ 2 ≤ degrees v) := by
      intro hv
      apply h
      exact ⟨v, hv.1, by rw [← hdegrees v]; exact hv.2⟩
    simpa [h2VertexTest] using hp

/-- Greedy support-coordinate realization of the constant H2 selected total. -/
def h2BoundaryCounts {n : Nat} (G : CompactInstance n) (v : Fin n) : List Int :=
  fillIntegerBoundaryCounts (graphIntegerCapacities G.support (singletonShore v)) 2

/-- The actual allocated list is admissible, sums to two, and has exact ratio two. -/
theorem h2_boundary_counts_correct {n : Nat} (G : CompactInstance n) (v : Fin n)
    (h : H2Shore G (singletonShore v)) :
    CompactAdmissible G (singletonShore v) (h2BoundaryCounts G v) ∧
      (h2BoundaryCounts G v).sum = 2 ∧ compactPairDensity G (singletonShore v) (h2BoundaryCounts G v) = 2 := by
  have hb : (2 : Int) ≤ (boundaryMultiplicity G.support (singletonShore v) : Int) := by
    have hnat := h.2.2
    omega
  obtain ⟨hbounds, hsum⟩ := fill_graph_integer_boundary_counts G.support (singletonShore v) 2 (by omega) hb
  change GraphIntegerBoundaryCounts G.support (singletonShore v) (h2BoundaryCounts G v) at hbounds
  change (h2BoundaryCounts G v).sum = 2 at hsum
  refine ⟨⟨h.1, hbounds, ?_, ?_⟩, hsum, compact_h2_value G _ h.2.1 _ hsum⟩
  · rw [h.2.1, hsum]
    decide
  · rw [h.2.1, hsum]
    decide

def h2WitnessFromDegrees {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    Option (CompactPair n) :=
  (findH2Vertex G degrees).map (fun v => (singletonShore v, h2BoundaryCounts G v))

/-- A successful global scan returns the actual admissible compact two-copy pair. -/
theorem h2_witness_correct {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v) (U : Shore n) (ys : List Int)
    (h : h2WitnessFromDegrees G degrees = some (U, ys)) :
    H2Shore G U ∧ CompactAdmissible G U ys ∧ ys.sum = 2 ∧ compactPairDensity G U ys = 2 := by
  unfold h2WitnessFromDegrees at h
  cases hv : findH2Vertex G degrees with
  | none => simp [hv] at h
  | some v =>
    simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hs := find_h2_vertex_correct G degrees hdegrees v hv
    exact ⟨hs, h2_boundary_counts_correct G v hs⟩

/-- Reconstruction returns none exactly for the empty H2 family. -/
theorem h2_witness_none_iff {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v) :
    h2WitnessFromDegrees G degrees = none ↔ ¬ ∃ U, H2Shore G U := by
  simpa [h2WitnessFromDegrees] using find_h2_vertex_none_iff G degrees hdegrees

/-- The compact witness uses one coordinate per crossing support record. -/
theorem h2_witness_count_length {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v) (U : Shore n) (ys : List Int)
    (h : h2WitnessFromDegrees G degrees = some (U, ys)) :
    ys.length = (boundaryEdges G.support U).length ∧ ys.length ≤ G.support.length := by
  have hc := (h2_witness_correct G degrees hdegrees U ys h).2.1.2.1
  have hl := graph_integer_boundary_counts_length hc
  refine ⟨hl, ?_⟩
  rw [hl]
  exact List.length_filter_le _ _

end Paper2
