import Paper2.FlowReachability

/-!
The explicit two-orientation residual arc list, its correspondence with residual
steps, and magnitude bounds derived from the original ordered capacity records.
-/

namespace Paper2
namespace Flow

def forwardResidual (e : Entry V) : Arc V :=
  ⟨e.arc.tail, e.arc.head, e.arc.capacity - e.amount⟩

def reverseResidual (e : Entry V) : Arc V :=
  ⟨e.arc.head, e.arc.tail, e.amount⟩

def residualArcs (entries : List (Entry V)) : List (Arc V) :=
  entries.flatMap fun e => [forwardResidual e, reverseResidual e]

@[simp] theorem residual_arcs_length (entries : List (Entry V)) :
    (residualArcs entries).length = 2 * entries.length := by
  induction entries with
  | nil => rfl
  | cons e es ih => simp [residualArcs] at *; omega

/-- Zero-capacity residual records are retained but never form a positive step. -/
theorem residual_step_iff_arc (entries : List (Entry V)) (u v : V) :
    ResidualStep entries u v ↔
      ∃ a ∈ residualArcs entries, a.tail = u ∧ a.head = v ∧ 0 < a.capacity := by
  constructor
  · rintro ⟨e, he, h | h⟩
    · refine ⟨forwardResidual e, ?_, h.1, h.2.1, ?_⟩
      · apply List.mem_flatMap.mpr
        exact ⟨e, he, by simp⟩
      · simp only [forwardResidual]; omega
    · refine ⟨reverseResidual e, ?_, h.1, h.2.1, h.2.2⟩
      apply List.mem_flatMap.mpr
      exact ⟨e, he, by simp⟩
  · rintro ⟨a, ha, ht, hh, hp⟩
    obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨e, he, Or.inl ⟨ht, hh, by simp only [forwardResidual] at hp; omega⟩⟩
    · exact ⟨e, he, Or.inr ⟨ht, hh, hp⟩⟩

/-- The residual pair's capacities sum to its original arc capacity. -/
theorem residual_pair_capacity (e : Entry V) :
    (forwardResidual e).capacity + (reverseResidual e).capacity = e.arc.capacity := by
  have h := e.bounded
  simp [forwardResidual, reverseResidual]
  omega

/-- Opposite residual capacities conserve the total input capacity. -/
theorem residual_capacity_sum (entries : List (Entry V)) :
    capacitySum (residualArcs entries) = capacitySum (network entries) := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    have hp := residual_pair_capacity e
    simp only [residualArcs, List.flatMap_cons, List.cons_append, List.nil_append,
      capacitySum, List.map_cons, List.sum_cons, network] at *
    omega

private theorem member_capacity_le_sum (arcs : List (Arc V)) (a : Arc V)
    (ha : a ∈ arcs) : a.capacity ≤ capacitySum arcs := by
  induction arcs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst a; simp [capacitySum]
    · have := ih h
      simp only [capacitySum, List.map_cons, List.sum_cons] at *
      omega

theorem residual_capacity_le_total (entries : List (Entry V)) (a : Arc V)
    (ha : a ∈ residualArcs entries) : a.capacity ≤ capacitySum (network entries) := by
  rw [← residual_capacity_sum]
  exact member_capacity_le_sum _ _ ha

theorem flow_amount_le_total (entries : List (Entry V)) (e : Entry V)
    (he : e ∈ entries) : e.amount ≤ capacitySum (network entries) := by
  have ha : e.arc ∈ network entries := List.mem_map.mpr ⟨e, he, rfl⟩
  have hc := member_capacity_le_sum _ _ ha
  have hb := e.bounded
  omega

/-- A conserved source value is bounded by total capacity for every source cut. -/
theorem flow_value_le_total {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (hc : Conserved entries s t) :
    divergence entries s ≤ (capacitySum (network entries) : Int) := by
  let U : Fin n → Bool := fun v => decide (v = s)
  have hs : U s = true := by simp [U]
  have ht : U t = false := by simp [U, Ne.symm hst]
  have hd := flow_value_le_cut entries s t hc U hs ht
  have hb := directed_cut_le_capacity_sum (network entries) U
  omega

end Flow
end Paper2
