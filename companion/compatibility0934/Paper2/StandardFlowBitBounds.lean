import Paper2.StandardBitBounds
import Paper2.FlowStateBitBounds
import Paper2.IntermediateArithmeticBounds

/-!
The Appendix A parameter envelope is propagated to actual ordinary cut
subproblems and accepted prefixes of the executable flow implementation.
These statements include transient augmentation sums before cancellation.
-/
namespace Paper2

private theorem standard_nat_budget_bits {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (z : Nat) (hz : z ≤ 3 * oracleIntegerBudget G p) :
    signedBitLength (z : Int) ≤ standardOracleIntegerBits G :=
  standard_oracle_integer_bits_of_height G p hp z (by simpa only [Int.natAbs_natCast])

/-- Every accepted flow prefix inherits its original capacities, so no separate
correctness or boundedness premise about its flow records is needed. -/
theorem standard_flow_prefix_integer_bits {n N : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (arcs : List (Flow.Arc (Fin N))) (s t : Fin N) (hst : s ≠ t)
    (hbudget : Flow.capacitySum arcs ≤ oracleIntegerBudget G p)
    (k : Nat) (entries : List (Flow.Entry (Fin N))) (memory : Flow.QueueMachineMemory N)
    (hr : Flow.QueueFlowPrefix arcs s t k entries memory) :
    (∀ e ∈ entries, signedBitLength (e.amount : Int) ≤ standardOracleIntegerBits G) ∧
    (∀ a ∈ Flow.residualArcs entries,
      signedBitLength (a.capacity : Int) ≤ standardOracleIntegerBits G) ∧
    signedBitLength (Flow.divergence entries s) ≤ standardOracleIntegerBits G := by
  have hi := Flow.queue_flow_prefix_invariant arcs s t k entries memory hr
  have hn := Flow.augmenting_run_network s t (Flow.zeroFlow arcs) entries k hi.2.2.2
  rw [Flow.zero_flow_network] at hn
  have hentry : Flow.capacitySum (Flow.network entries) ≤ oracleIntegerBudget G p := by
    rw [hn]
    exact hbudget
  have hb := flow_and_residual_budget entries (oracleIntegerBudget G p) hentry
  refine ⟨?_,?_,?_⟩
  · intro e he
    apply standard_nat_budget_bits G p hp
    have hm := hb.1 e he
    omega
  · intro a ha
    apply standard_nat_budget_bits G p hp
    have hm := hb.2 a ha
    omega
  · have hc := Flow.augmenting_run_conserved s t _ _ k
      (Flow.zero_flow_conserved arcs s t) hi.2.2.2
    have hv := Flow.flow_value_le_total entries s t hst hc
    have hpos := Flow.augmenting_run_value_growth s t hst _ _ k hi.2.2.2
    rw [Flow.zero_flow_divergence] at hpos
    apply standard_oracle_integer_bits_of_height G p hp
    omega

/-- The concrete atomic/forced network supplies the capacity premise above. -/
theorem standard_ordinary_subproblem_flow_prefix_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (p : StoredParameter)
    (hp : parameterHeight p ≤ standardParameterHeightBound G) (F : AtomicDescriptor n)
    (I O : List (Fin (contractEnumeration F.inside F.outside).vertices.length)) :
    let arcs := Cut.directedImage
      (encodedForcedCutEdges (encodedAtomicNetwork G j p.numerator p.denominator F) I O)
    let s := (contractEnumeration I O).encode .source
    let t := (contractEnumeration I O).encode .sink
    ∀ k entries memory, Flow.QueueFlowPrefix arcs s t k entries memory →
      (∀ e ∈ entries, signedBitLength (e.amount : Int) ≤ standardOracleIntegerBits G) ∧
      (∀ a ∈ Flow.residualArcs entries,
        signedBitLength (a.capacity : Int) ≤ standardOracleIntegerBits G) ∧
      signedBitLength (Flow.divergence entries s) ≤ standardOracleIntegerBits G := by
  dsimp only
  intro k entries memory hr
  exact standard_flow_prefix_integer_bits G p hp _ _ _
    (contracted_source_sink_distinct I O)
    (ordinary_subproblem_capacity_budget G ha j p F I O) k entries memory hr

/-- Pre-update additions and subtractions also obey the same signed-bit budget. -/
theorem standard_flow_augmentation_integer_bits {n N : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (entries : List (Flow.Entry (Fin N))) (s t : Fin N) (hst : s ≠ t)
    (hbudget : Flow.capacitySum (Flow.network entries) ≤ oracleIntegerBudget G p)
    (path : List (Flow.Move entries)) (hpath : Flow.IndexedPath entries s path t)
    (e : Flow.Entry (Fin N)) (he : e ∈ entries) :
    signedBitLength (Flow.bottleneck path : Int) ≤ standardOracleIntegerBits G ∧
    signedBitLength (e.amount + Flow.bottleneck path : Int) ≤ standardOracleIntegerBits G ∧
    signedBitLength ((e.amount - Flow.bottleneck path : Nat) : Int) ≤ standardOracleIntegerBits G ∧
    signedBitLength ((e.arc.capacity - e.amount : Nat) : Int) ≤ standardOracleIntegerBits G := by
  have h := Flow.augmentation_intermediate_bound s t hst path hpath e he
  refine ⟨?_,?_,?_,?_⟩
  · apply standard_nat_budget_bits G p hp
    omega
  · have hcast : (e.amount + Flow.bottleneck path : Int) =
        ((e.amount + Flow.bottleneck path : Nat) : Int) := by simp
    rw [hcast]
    apply standard_nat_budget_bits G p hp
    omega
  · apply standard_nat_budget_bits G p hp
    omega
  · apply standard_nat_budget_bits G p hp
    omega

theorem standard_directed_cut_bits {n N : Nat} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (arcs : List (Flow.Arc (Fin N)))
    (hbudget : Flow.capacitySum arcs ≤ oracleIntegerBudget G p) (U : Shore N) :
    signedBitLength (Flow.directedCutCapacity arcs U : Int) ≤ standardOracleIntegerBits G := by
  apply standard_nat_budget_bits G p hp
  have h := Flow.directed_cut_le_capacity_sum arcs U
  omega

/-- Intermediate cut-minus-shift and final shifted residual are covered. -/
theorem standard_cut_recovery_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (p : StoredParameter)
    (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (cut : Nat) (hcut : cut ≤ oracleIntegerBudget G p) :
    signedBitLength ((cut : Int) - (clearedNegativeShift G j p.numerator p.denominator : Int)) ≤
      standardOracleIntegerBits G ∧
    signedBitLength ((cut : Int) - (clearedNegativeShift G j p.numerator p.denominator : Int) +
      clearedResidualConstant j p.numerator p.denominator) ≤ standardOracleIntegerBits G := by
  have h := oracle_integer_budget_bounds G ha j p
  have hb := cut_recovery_intermediate_bound cut
    (clearedNegativeShift G j p.numerator p.denominator)
    (clearedResidualConstant j p.numerator p.denominator) (oracleIntegerBudget G p)
    hcut h.2.1 h.2.2.1
  constructor
  · apply standard_oracle_integer_bits_of_height G p hp
    omega
  · exact standard_oracle_integer_bits_of_height G p hp _ hb.2

private theorem standard_member_arc_capacity_le {V : Type} (arcs : List (Flow.Arc V))
    (a : Flow.Arc V) (ha : a ∈ arcs) : a.capacity ≤ Flow.capacitySum arcs := by
  induction arcs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [Flow.capacitySum]
    · have h := ih ha
      simp only [Flow.capacitySum,List.map_cons,List.sum_cons] at *
      omega

theorem standard_arc_capacity_bits {n : Nat} {V : Type} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (arcs : List (Flow.Arc V))
    (hbudget : Flow.capacitySum arcs ≤ oracleIntegerBudget G p)
    (a : Flow.Arc V) (ha : a ∈ arcs) :
    signedBitLength (a.capacity : Int) ≤ standardOracleIntegerBits G := by
  apply standard_nat_budget_bits G p hp
  have h := standard_member_arc_capacity_le arcs a ha
  omega

private theorem standard_oracle_budget_positive {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) : 0 < oracleIntegerBudget G p := by
  unfold oracleIntegerBudget
  exact Nat.mul_pos (Nat.mul_pos (by decide) (parameter_height_positive p)) (by omega)

/-- The C+1 initial sentinel and every actual bottleneck-scan accumulator are
covered as well as the genuine path bottleneck. -/
theorem standard_bottleneck_scan_bits {n : Nat} {V : Type} (G : CompactInstance n)
    (p : StoredParameter) (hp : parameterHeight p ≤ standardParameterHeightBound G)
    (entries : List (Flow.Entry V))
    (hbudget : Flow.capacitySum (Flow.network entries) ≤ oracleIntegerBudget G p)
    (path : List (Flow.Move entries)) (k : Nat) :
    signedBitLength (Flow.capacitySum (Flow.network entries) + 1 : Int) ≤
      standardOracleIntegerBits G ∧
    signedBitLength (((Flow.arrayBottleneckCounted entries.toArray
      (Flow.capacitySum (Flow.network entries)+1) (path.drop k)).1 : Nat) : Int) ≤
      standardOracleIntegerBits G := by
  have hpos := standard_oracle_budget_positive G p
  have h := Flow.array_bottleneck_intermediate_bound entries.toArray
    (Flow.capacitySum (Flow.network entries)+1) (path.drop k)
  constructor
  · have hcast : (Flow.capacitySum (Flow.network entries) + 1 : Int) =
        ((Flow.capacitySum (Flow.network entries) + 1 : Nat) : Int) := by simp
    rw [hcast]
    apply standard_nat_budget_bits G p hp
    omega
  · apply standard_nat_budget_bits G p hp
    omega

end Paper2
