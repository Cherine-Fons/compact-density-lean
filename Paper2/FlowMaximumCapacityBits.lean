import Paper2.FlowStateBitBounds

/-!
The maximum-capacity form of the flow lemma's logarithmic bound. `ceilLog2`
is characterized by x ≤ 2^k iff ceilLog2 x ≤ k; thus the power inequality
below is the exact integer counterpart of the displayed real-log inequality.
It concerns flow values and residual capacities, not the separate C+1
bottleneck sentinel or temporary forward-push sum bounded by 2C.
-/

namespace Paper2
namespace Flow

def ceilLog2 (x : Nat) : Nat := if x ≤ 1 then 0 else (x-1).log2+1

/-- Characterization of the least nonnegative power-of-two exponent that
majorizes x; in particular ceilLog2 1=0. -/
theorem ceil_log2_le_iff (x k : Nat) : ceilLog2 x ≤ k ↔ x ≤ 2^k := by
  unfold ceilLog2
  split
  · have hpow : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    omega
  · have hx : x-1 ≠ 0 := by omega
    constructor
    · intro h
      have hp := (Nat.log2_lt hx).mp (show (x-1).log2 < k by omega)
      omega
    · intro h
      have hl := (Nat.log2_lt hx).mpr (show x-1 < 2^k by omega)
      omega

theorem le_power_ceil_log2 (x : Nat) : x ≤ 2^(ceilLog2 x) :=
  (ceil_log2_le_iff x (ceilLog2 x)).mp (Nat.le_refl _)

theorem ceil_log2_one : ceilLog2 1 = 0 := by decide

def maximumArcCapacity : List (Arc V) → Nat
  | [] => 0
  | a :: arcs => max a.capacity (maximumArcCapacity arcs)

theorem maximum_arc_capacity_nil : maximumArcCapacity ([] : List (Arc V))=0 := rfl

theorem arc_capacity_le_maximum (arcs : List (Arc V)) (a : Arc V) (ha : a ∈ arcs) :
    a.capacity ≤ maximumArcCapacity arcs := by
  induction arcs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ha) (Nat.le_max_right _ _)

theorem capacity_sum_le_count_times_maximum (arcs : List (Arc V)) :
    capacitySum arcs ≤ arcs.length*maximumArcCapacity arcs := by
  induction arcs with
  | nil => exact Nat.le_refl _
  | cons a arcs ih =>
    have hhead := Nat.le_max_left a.capacity (maximumArcCapacity arcs)
    have htail := Nat.mul_le_mul_left arcs.length
      (Nat.le_max_right a.capacity (maximumArcCapacity arcs))
    simp only [capacitySum,List.map_cons,List.sum_cons,List.length_cons,
      maximumArcCapacity,Nat.add_mul,Nat.one_mul] at *
    omega

theorem capacity_sum_zero_safe_product (arcs : List (Arc V)) :
    capacitySum arcs+1 ≤ (arcs.length+1)*(maximumArcCapacity arcs+1) := by
  have hc := capacity_sum_le_count_times_maximum arcs
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

def maximumCapacityLogBound (arcs : List (Arc V)) : Nat :=
  ceilLog2 (maximumArcCapacity arcs+1)+ceilLog2 (arcs.length+1)

theorem capacity_sum_maximum_power_bound (arcs : List (Arc V)) :
    capacitySum arcs+1 ≤ 2^(maximumCapacityLogBound arcs) := by
  have hc := capacity_sum_zero_safe_product arcs
  have hp := Nat.mul_le_mul (le_power_ceil_log2 (arcs.length+1))
    (le_power_ceil_log2 (maximumArcCapacity arcs+1))
  have he : 2^(ceilLog2 (arcs.length+1))*2^(ceilLog2 (maximumArcCapacity arcs+1)) =
      2^(maximumCapacityLogBound arcs) := by
    rw [← Nat.pow_add]
    unfold maximumCapacityLogBound
    rw [Nat.add_comm]
  rw [he] at hp
  exact Nat.le_trans hc hp

/-- Equivalent integer ceil-log form of log2(1+z) ≤ l+ceil(log2(E+1)). -/
theorem capacity_bounded_maximum_log {V : Type} (arcs : List (Arc V)) (z : Nat)
    (hz : z ≤ capacitySum arcs) :
    z+1 ≤ 2^(maximumCapacityLogBound arcs) ∧
      ceilLog2 (z+1) ≤ ceilLog2 (maximumArcCapacity arcs+1)+ceilLog2 (arcs.length+1) := by
  have hp := capacity_sum_maximum_power_bound arcs
  have hz' : z+1 ≤ 2^(maximumCapacityLogBound arcs) := by omega
  exact ⟨hz',(ceil_log2_le_iff _ _).mpr hz'⟩

theorem flow_record_maximum_log (entries : List (Entry V)) (arcs : List (Arc V))
    (hnet : network entries=arcs) (e : Entry V) (he : e ∈ entries) :
    ceilLog2 (e.amount+1) ≤ maximumCapacityLogBound arcs := by
  have h := flow_amount_le_total entries e he
  rw [hnet] at h
  exact (capacity_bounded_maximum_log arcs e.amount h).2

theorem residual_record_maximum_log (entries : List (Entry V)) (arcs : List (Arc V))
    (hnet : network entries=arcs) (a : Arc V) (ha : a ∈ residualArcs entries) :
    ceilLog2 (a.capacity+1) ≤ maximumCapacityLogBound arcs := by
  have h := residual_capacity_le_total entries a ha
  rw [hnet] at h
  exact (capacity_bounded_maximum_log arcs a.capacity h).2

/-- Every actual accepted flow prefix satisfies the displayed maximum-capacity
bound for its total source flow, each stored flow amount and each residual arc. -/
theorem flow_prefix_maximum_capacity_bounds {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (k : Nat) (entries : List (Entry (Fin n)))
    (memory : QueueMachineMemory n) (hprefix : QueueFlowPrefix arcs s t k entries memory) :
    0 ≤ divergence entries s ∧
      ceilLog2 ((divergence entries s).toNat+1) ≤ maximumCapacityLogBound arcs ∧
      (∀ e ∈ entries, ceilLog2 (e.amount+1) ≤ maximumCapacityLogBound arcs) ∧
      (∀ a ∈ residualArcs entries, ceilLog2 (a.capacity+1) ≤ maximumCapacityLogBound arcs) := by
  have hi := queue_flow_prefix_invariant arcs s t k entries memory hprefix
  have hr := hi.2.2.2
  have hnet : network entries=arcs := by simpa using augmenting_run_network s t _ _ _ hr
  have hc := augmenting_run_conserved s t _ _ _ (zero_flow_conserved arcs s t) hr
  have hpos := augmenting_run_value_growth s t hst _ _ _ hr
  rw [zero_flow_divergence] at hpos
  have hv := flow_value_le_total entries s t hst hc
  rw [hnet] at hv
  refine ⟨by omega,(capacity_bounded_maximum_log arcs (divergence entries s).toNat (by omega)).2,
    fun e he => flow_record_maximum_log entries arcs hnet e he,
    fun a ha => residual_record_maximum_log entries arcs hnet a ha⟩

theorem empty_capacity_log_bound : maximumCapacityLogBound ([] : List (Arc V))=0 := by
  simp only [maximumCapacityLogBound,maximumArcCapacity,List.length_nil,Nat.zero_add,
    ceil_log2_one,Nat.add_zero]

end Flow
end Paper2
