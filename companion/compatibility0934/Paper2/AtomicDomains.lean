import Paper2.AtomicCombinations

/-! Exact branch decomposition into fixed atomic parity families. -/

namespace Paper2

private theorem sum_lt_sum_iff_atomic {α : Type} (vs : List α) (f g : α → Nat)
    (hle : ∀ v ∈ vs, f v ≤ g v) :
    (vs.map f).sum < (vs.map g).sum ↔ ∃ v ∈ vs, f v < g v := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv := hle v (by simp)
    have ht : ∀ w ∈ vs, f w ≤ g w := fun w hw => hle w (by simp [hw])
    have aux (xs : List α) (hx : ∀ w ∈ xs, f w ≤ g w) :
        (xs.map f).sum ≤ (xs.map g).sum := by
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        have hxx := hx x (by simp)
        have hr := ihx (fun w hw => hx w (by simp [hw]))
        simp only [List.map_cons, List.sum_cons]; omega
    have hsum := aux vs ht
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    constructor
    · intro h
      by_cases hs : f v < g v
      · exact ⟨v, by simp, hs⟩
      · have heq : f v = g v := by omega
        have htail : (vs.map f).sum < (vs.map g).sum := by omega
        obtain ⟨w, hw, hlt⟩ := (ih ht).mp htail
        exact ⟨w, by simp [hw], hlt⟩
    · rintro ⟨w, hw, hlt⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      · have htail := (ih ht).mpr ⟨w, hw, hlt⟩
        omega

/-- Under Active, positive summed slack is witnessed at one selected vertex. -/
theorem active_gap_positive_iff {n : Nat} (G : CompactInstance n) (ha : Active G)
    (U : Shore n) :
    0 < branchD G U - branchS G U ↔
      ∃ v : Fin n, U v = true ∧ G.capacity v < vertexDegree G.support v := by
  have h := sum_lt_sum_iff_atomic (selectedVertices U) G.capacity
    (vertexDegree G.support) (fun v _ => ha v)
  simp only [mem_selectedVertices] at h
  unfold branchD branchS shoreCapacity shoreDegreeSum
  constructor
  · intro hg
    apply h.mp
    omega
  · intro hg
    have hh := h.mpr hg
    omega

/-- Positive boundary multiplicity means an actual support edge crosses. -/
theorem boundary_positive_iff_crossing {n : Nat} (es : List (SupportEdge n)) (U : Shore n) :
    0 < boundaryMultiplicity es U ↔ ∃ e ∈ es, edgeCrosses U e = true := by
  induction es with
  | nil => simp [boundaryMultiplicity]
  | cons e es ih =>
    have hq := e.multiplicity_pos
    cases hc : edgeCrosses U e <;>
      simp [boundaryMultiplicity, edgeBoundaryCount, hc] at ih ⊢
    · exact ih
    · omega

def surplusVertices {n : Nat} (G : CompactInstance n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (G.capacity v < vertexDegree G.support v))

def largeCapacityVertices {n : Nat} (G : CompactInstance n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (2 ≤ G.capacity v))

def unitCapacityVertices {n : Nat} (G : CompactInstance n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (G.capacity v = 1))

@[simp] theorem mem_surplus_vertices {n : Nat} (G : CompactInstance n) (v : Fin n) :
    v ∈ surplusVertices G ↔ G.capacity v < vertexDegree G.support v := by
  simp [surplusVertices]

@[simp] theorem mem_large_capacity_vertices {n : Nat} (G : CompactInstance n) (v : Fin n) :
    v ∈ largeCapacityVertices G ↔ 2 ≤ G.capacity v := by simp [largeCapacityVertices]

@[simp] theorem mem_unit_capacity_vertices {n : Nat} (G : CompactInstance n) (v : Fin n) :
    v ∈ unitCapacityVertices G ↔ G.capacity v = 1 := by simp [unitCapacityVertices]

/-- Exact L1 union with both orientations of each support edge. -/
theorem low1_atomic_decomposition {n : Nat} (G : CompactInstance n) (ha : Active G)
    (U : Shore n) :
    BranchDomain G .low1 U ↔
      ∃ p : Fin n, p ∈ surplusVertices G ∧ ∃ e ∈ G.support,
        AtomicFamily (plusTerminals G) false [p,e.u] [e.v] U ∨
        AtomicFamily (plusTerminals G) false [p,e.v] [e.u] U := by
  have hpar := plus_terminal_parity G U
  have hgap := active_gap_positive_iff G ha U
  have hboundary := boundary_positive_iff_crossing G.support U
  constructor
  · rintro ⟨hp, hb, hg⟩
    obtain ⟨p, hUp, hP⟩ := hgap.mp hg
    have hbpos : 0 < boundaryMultiplicity G.support U := by unfold branchB at hb; omega
    obtain ⟨e, he, hc⟩ := hboundary.mp hbpos
    refine ⟨p, (mem_surplus_vertices G p).mpr hP, e, he, ?_⟩
    have ht : terminalCount (plusTerminals G) U % 2 = 0 := by omega
    cases hu : U e.u <;> cases hv : U e.v <;> simp [edgeCrosses, hu, hv] at hc
    · exact Or.inr (by simp [AtomicFamily, hUp, hu, hv, ht])
    · exact Or.inl (by simp [AtomicFamily, hUp, hu, hv, ht])
  · rintro ⟨p, hP, e, he, hatom⟩
    have hp := (mem_surplus_vertices G p).mp hP
    have hdata : U p = true ∧ edgeCrosses U e = true ∧
        terminalCount (plusTerminals G) U % 2 = 0 := by
      rcases hatom with h | h
      · have huv := h.1 e.u (by simp)
        have hvv := h.2.1 e.v (by simp)
        exact ⟨h.1 p (by simp), by simp [edgeCrosses, huv, hvv], h.2.2⟩
      · have huv := h.2.1 e.u (by simp)
        have hvv := h.1 e.v (by simp)
        exact ⟨h.1 p (by simp), by simp [edgeCrosses, huv, hvv], h.2.2⟩
    have hb := hboundary.mpr ⟨e, he, hdata.2.1⟩
    refine ⟨by omega, ?_, hgap.mpr ⟨p, hdata.1, hp⟩⟩
    unfold branchB; omega

/-- Exact H1 union with both orientations of each support edge. -/
theorem high1_atomic_decomposition {n : Nat} (G : CompactInstance n) (U : Shore n) :
    BranchDomain G .high1 U ↔ ∃ e ∈ G.support,
      AtomicFamily (capacityTerminals G) false [e.u] [e.v] U ∨
      AtomicFamily (capacityTerminals G) false [e.v] [e.u] U := by
  have hpar := capacity_terminal_parity G U
  have hboundary := boundary_positive_iff_crossing G.support U
  constructor
  · rintro ⟨hp, hb⟩
    have hbpos : 0 < boundaryMultiplicity G.support U := by unfold branchB at hb; omega
    obtain ⟨e, he, hc⟩ := hboundary.mp hbpos
    refine ⟨e, he, ?_⟩
    have ht : terminalCount (capacityTerminals G) U % 2 = 0 := by omega
    cases hu : U e.u <;> cases hv : U e.v <;> simp [edgeCrosses, hu, hv] at hc
    · exact Or.inr (by simp [AtomicFamily, hu, hv, ht])
    · exact Or.inl (by simp [AtomicFamily, hu, hv, ht])
  · rintro ⟨e, he, hatom⟩
    have hdata : edgeCrosses U e = true ∧ terminalCount (capacityTerminals G) U % 2 = 0 := by
      rcases hatom with h | h
      · have hu := h.1 e.u (by simp)
        have hv := h.2.1 e.v (by simp)
        exact ⟨by simp [edgeCrosses, hu, hv], h.2.2⟩
      · have hu := h.2.1 e.u (by simp)
        have hv := h.1 e.v (by simp)
        exact ⟨by simp [edgeCrosses, hu, hv], h.2.2⟩
    have hb := hboundary.mpr ⟨e, he, hdata.1⟩
    refine ⟨by omega, ?_⟩
    unfold branchB; omega

private theorem member_le_nat_sum_atomic (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have ht := ih hx
      simp only [List.sum_cons]; omega

private theorem sum_map_ones_atomic {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 1) : (xs.map f).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [hx, ht, Nat.add_comm]

/-- Exact H0 union, using canonical three-element sublists of the unit vertices. -/
theorem high0_atomic_decomposition {n : Nat} (G : CompactInstance n) (U : Shore n) :
    BranchDomain G .high0 U ↔
      (∃ a : Fin n, a ∈ largeCapacityVertices G ∧
        AtomicFamily (capacityTerminals G) true [a] [] U) ∨
      (∃ I ∈ chooseSublists 3 (unitCapacityVertices G),
        AtomicFamily (capacityTerminals G) true I [] U) := by
  classical
  have hp := capacity_terminal_parity G U
  constructor
  · rintro ⟨hodd, hlarge⟩
    have ht : terminalCount (capacityTerminals G) U % 2 = 1 := by omega
    by_cases hbig : ∃ a : Fin n, U a = true ∧ 2 ≤ G.capacity a
    · obtain ⟨a, ha, hc⟩ := hbig
      exact Or.inl ⟨a, (mem_large_capacity_vertices G a).mpr hc,
        by simp [AtomicFamily, ha, ht]⟩
    · have hall : ∀ v ∈ selectedVertices U, G.capacity v = 1 := by
        intro v hv
        have huv := (mem_selectedVertices U v).mp hv
        have hn : ¬ 2 ≤ G.capacity v := fun hh => hbig ⟨v, huv, hh⟩
        have hpos := G.capacity_pos v
        omega
      have hsum := sum_map_ones_atomic (selectedVertices U) G.capacity hall
      have hlen : 3 ≤ (selectedVertices U).length := by
        unfold branchS shoreCapacity at hlarge
        omega
      have hfilter : (selectedVertices U).filter (fun v => decide (G.capacity v = 1)) =
          selectedVertices U := by
        apply List.filter_eq_self.mpr
        intro v hv
        simp [hall v hv]
      have hsub : (selectedVertices U).Sublist (unitCapacityVertices G) := by
        have hh := (List.filter_sublist (l := List.finRange n) (p := U)).filter
          (fun v => decide (G.capacity v = 1))
        change ((selectedVertices U).filter _).Sublist (unitCapacityVertices G) at hh
        simpa only [hfilter] using hh
      let I := (selectedVertices U).take 3
      have hI : I ∈ chooseSublists 3 (unitCapacityVertices G) := by
        apply (mem_choose_sublists _ _ _).mpr
        exact ⟨(List.take_sublist 3 (selectedVertices U)).trans hsub,
          by simp [I, List.length_take, Nat.min_eq_left hlen]⟩
      refine Or.inr ⟨I, hI, ?_⟩
      refine ⟨?_, by simp, ht⟩
      intro v hv
      exact (mem_selectedVertices U v).mp ((List.take_sublist 3 (selectedVertices U)).subset hv)
  · intro h
    have hterminal : terminalCount (capacityTerminals G) U % 2 = 1 := by
      rcases h with ⟨a, _, ha⟩ | ⟨I, _, hI⟩
      · exact ha.2.2
      · exact hI.2.2
    refine ⟨by omega, ?_⟩
    rcases h with ⟨a, hlarge, ha⟩ | ⟨I, hcomb, hI⟩
    · have hcap := (mem_large_capacity_vertices G a).mp hlarge
      have hUa := ha.1 a (by simp)
      have hmem : G.capacity a ∈ (selectedVertices U).map G.capacity :=
        List.mem_map.mpr ⟨a, (mem_selectedVertices U a).mpr hUa, rfl⟩
      have hle := member_le_nat_sum_atomic _ _ hmem
      unfold branchS shoreCapacity at *
      omega
    · have hlen := ((mem_choose_sublists _ _ _).mp hcomb).2
      have hnodup : I.Nodup := choose_sublists_member_nodup _ _ _
        ((List.nodup_finRange n).filter _) hcomb
      have hsubset : I ⊆ selectedVertices U := by
        intro v hv
        exact (mem_selectedVertices U v).mpr (hI.1 v hv)
      have hcard := hnodup.length_le_of_subset hsubset
      have hcapacity := selected_vertices_length_le_capacity G U
      unfold branchS
      omega

end Paper2
