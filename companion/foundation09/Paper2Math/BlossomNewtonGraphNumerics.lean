import Paper2Math.BlossomNewtonGraphSolver
import Paper2Math.LRTCapacityBounds

/-!
Numeric closure for the actual graph solver. Every queried stored parameter,
including rejected reflections, is connected to its finite cleared blossom
graph and to every accepted prefix of every ordinary flow query made while
constructing that graph's cut tree.
-/
noncomputable section
namespace Paper2Math.BlossomGraph
open Paper2
open Paper2Math.BlossomNewton Paper2Math.WYZReal
open Paper2Math.LRTWholeClass Paper2Math.GomoryHu
open scoped Rat

def acceleratedParameterExponent {n : Nat} (G : CompactInstance n) : Nat :=
  50*WholeClass.dimension G*((WholeClass.dimension G).log2+1)*
    parameterBitIncrement (totalMultiplicity G.support)

theorem accelerated_actual_query_height {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p ∈ (accelerated G ha).queries) :
    parameterHeight p ≤ 2^acceleratedParameterExponent G := by
  rw [(accelerated_refines G ha).2] at hp
  obtain ⟨k,hk,hr⟩ := accelerated_query_run (family G) (base G) (oracle G ha) _ p hp
  have hh := parameter_run_height (family G) (base G) (totalMultiplicity G.support)
    (data_bound G ha) (base_height G ha) k p hr
  have hrate := DKNVReal.accelerated_iteration_bound_rate (WholeClass.dimension G)
    (WholeClass.dimension_positive G)
  have hk' : k+1 ≤ 50*WholeClass.dimension G*((WholeClass.dimension G).log2+1) := by
    unfold DKNVReal.acceleratedIterationBound at hrate
    omega
  have hexp := Nat.mul_le_mul_right (parameterBitIncrement (totalMultiplicity G.support)) hk'
  exact hh.trans (Nat.pow_le_pow_right (by decide) hexp)

theorem standard_actual_query_height {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p ∈ (standard G ha).queries) :
    parameterHeight p ≤ 2^parameterBitIncrement (totalMultiplicity G.support) := by
  rw [(standard_refines G ha).2] at hp
  have hm := parameter_multiplier_le_power (totalMultiplicity G.support)
  rcases List.mem_cons.mp hp with rfl | hp
  · have hb := base_height G ha
    omega
  · cases he : initialQuery (family G) (base G) (oracle G ha) with
    | degree bound => simp only [he,List.not_mem_nil] at hp
    | iterate st =>
      rw [he] at hp
      obtain ⟨x,hx,rfl⟩ := standard_loop_query_shape (family G) (base G) (oracle G ha) _ st p hp
      have hs := standard_parameter_height (family G) (totalMultiplicity G.support)
        (data_bound G ha) x hx
      omega

theorem accelerated_query_finite_costs {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p ∈ (accelerated G ha).queries) :
    (∀ v, 0 ≤ WholeClass.clearedDegreeCost G p.numerator p.denominator v) ∧
    (∀ i, 0 ≤ WholeClass.clearedUnselectedCost G p.numerator p.denominator i) ∧
    (∀ i, 0 ≤ WholeClass.clearedSelectedCost G p.numerator p.denominator i) := by
  have hf : degreeBound G ≤ p.numerator /. (p.denominator : Int) := by
    apply stored_degree_feasible
    rw [(accelerated_refines G ha).2] at hp
    rw [base_value]
    exact accelerated_query_degree_feasible G (oracle G ha) p hp
  exact WholeClass.cleared_costs_nonnegative G ha p.numerator p.denominator
    (by exact_mod_cast p.denominator_pos) hf

theorem standard_query_finite_costs {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p ∈ (standard G ha).queries) :
    (∀ v, 0 ≤ WholeClass.clearedDegreeCost G p.numerator p.denominator v) ∧
    (∀ i, 0 ≤ WholeClass.clearedUnselectedCost G p.numerator p.denominator i) ∧
    (∀ i, 0 ≤ WholeClass.clearedSelectedCost G p.numerator p.denominator i) := by
  have hf : degreeBound G ≤ p.numerator /. (p.denominator : Int) := by
    apply stored_degree_feasible
    rw [(standard_refines G ha).2] at hp
    rw [base_value]
    exact standard_query_degree_feasible G (oracle G ha) p hp
  exact WholeClass.cleared_costs_nonnegative G ha p.numerator p.denominator
    (by exact_mod_cast p.denominator_pos) hf

def queryFlowGraphs {n : Nat} (G : CompactInstance n) (p : StoredParameter) :
    List (Graph (n+1)) :=
  flowGraphs executableCutEngine (flowBase G p (vertexEquiv n)) (List.finRange (n+1)) (n+1)

theorem query_flow_graph_count {n : Nat} (G : CompactInstance n) (p : StoredParameter) :
    (queryFlowGraphs G p).length = n := by
  simpa only [Nat.add_sub_cancel,queryFlowGraphs] using
    actual_flow_graph_count ((vertexEquiv n) none) (flowBase G p (vertexEquiv n))

theorem query_flow_graph_size {n : Nat} (G : CompactInstance n) (p : StoredParameter)
    (g : Graph (n+1)) (hg : g ∈ queryFlowGraphs G p) :
    g.length = G.support.length+n := by
  have hh := (flow_graphs_mass executableCutEngine _ _ _ g hg).2
  rw [flowBase,LRT.base_edges_length,augmented_edge_count] at hh
  exact hh

/-- Concrete arithmetic bit bound for every accepted prefix of every ordinary
flow query in every actual accelerated separation call. -/
theorem accelerated_all_flow_prefix_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p ∈ (accelerated G ha).queries)
    (g : Graph (n+1)) (hg : g ∈ queryFlowGraphs G p)
    (s t : Fin (n+1)) (hst : s ≠ t) (k : Nat)
    (entries : List (Flow.Entry (Fin (n+1)))) (memory : Flow.QueueMachineMemory (n+1))
    (hr : Flow.QueueFlowPrefix (Cut.directedImage g) s t k entries memory) :
    (∀ a ∈ entries, signedBitLength (a.amount : Int) ≤
      acceleratedParameterExponent G+(G.support.length+n+1).log2+
        (totalMultiplicity G.support+1).log2+7) ∧
    (∀ a ∈ Flow.residualArcs entries, signedBitLength (a.capacity : Int) ≤
      acceleratedParameterExponent G+(G.support.length+n+1).log2+
        (totalMultiplicity G.support+1).log2+7) ∧
    signedBitLength (Flow.divergence entries s) ≤
      acceleratedParameterExponent G+(G.support.length+n+1).log2+
        (totalMultiplicity G.support+1).log2+7 :=
  actual_flow_prefix_bits G ha p _ (accelerated_actual_query_height G ha p hp)
    (vertexEquiv n) g hg s t hst k entries memory hr

theorem standard_all_flow_prefix_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p ∈ (standard G ha).queries)
    (g : Graph (n+1)) (hg : g ∈ queryFlowGraphs G p)
    (s t : Fin (n+1)) (hst : s ≠ t) (k : Nat)
    (entries : List (Flow.Entry (Fin (n+1)))) (memory : Flow.QueueMachineMemory (n+1))
    (hr : Flow.QueueFlowPrefix (Cut.directedImage g) s t k entries memory) :
    (∀ a ∈ entries, signedBitLength (a.amount : Int) ≤
      parameterBitIncrement (totalMultiplicity G.support)+(G.support.length+n+1).log2+
        (totalMultiplicity G.support+1).log2+7) ∧
    (∀ a ∈ Flow.residualArcs entries, signedBitLength (a.capacity : Int) ≤
      parameterBitIncrement (totalMultiplicity G.support)+(G.support.length+n+1).log2+
        (totalMultiplicity G.support+1).log2+7) ∧
    signedBitLength (Flow.divergence entries s) ≤
      parameterBitIncrement (totalMultiplicity G.support)+(G.support.length+n+1).log2+
        (totalMultiplicity G.support+1).log2+7 :=
  actual_flow_prefix_bits G ha p _ (standard_actual_query_height G ha p hp)
    (vertexEquiv n) g hg s t hst k entries memory hr

end Paper2Math.BlossomGraph
