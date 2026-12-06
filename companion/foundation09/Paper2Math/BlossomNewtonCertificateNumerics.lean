import Paper2Math.BlossomNewtonCertificate
import Paper2Math.BlossomNewtonGraphNumerics

/-! The numeric conclusions concern the same paired counted execution as the
correctness and operation certificates. Trace erasure is proved, not assumed. -/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph
open Paper2Math.GomoryHu

theorem standard_solver_height {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p∈(standardSolver G ha).value.queries) :
    parameterHeight p≤2^(parameterBitIncrement (totalMultiplicity G.support)) := by
  rw [standard_solver_trace] at hp
  exact standard_actual_query_height G ha p hp

theorem standard_solver_finite_costs {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p∈(standardSolver G ha).value.queries) :
    (∀ v,0≤WholeClass.clearedDegreeCost G p.numerator p.denominator v) ∧
    (∀ i,0≤WholeClass.clearedUnselectedCost G p.numerator p.denominator i) ∧
    (∀ i,0≤WholeClass.clearedSelectedCost G p.numerator p.denominator i) := by
  rw [standard_solver_trace] at hp
  exact standard_query_finite_costs G ha p hp

theorem standard_solver_flow_prefix_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p∈(standardSolver G ha).value.queries)
    (g : Graph (n+1)) (hg : g∈queryFlowGraphs G p)
    (s t : Fin (n+1)) (hst : s≠t) (k : Nat)
    (entries : List (Flow.Entry (Fin (n+1)))) (memory : Flow.QueueMachineMemory (n+1))
    (hr : Flow.QueueFlowPrefix (Cut.directedImage g) s t k entries memory) :
    (∀ a∈entries,signedBitLength (a.amount:Int)≤
      parameterBitIncrement (totalMultiplicity G.support)+(G.support.length+n+1).log2+(totalMultiplicity G.support+1).log2+7) ∧
    (∀ a∈Flow.residualArcs entries,signedBitLength (a.capacity:Int)≤
      parameterBitIncrement (totalMultiplicity G.support)+(G.support.length+n+1).log2+(totalMultiplicity G.support+1).log2+7) ∧
    signedBitLength (Flow.divergence entries s)≤
      parameterBitIncrement (totalMultiplicity G.support)+(G.support.length+n+1).log2+(totalMultiplicity G.support+1).log2+7 := by
  rw [standard_solver_trace] at hp
  exact standard_all_flow_prefix_bits G ha p hp g hg s t hst k entries memory hr

theorem accelerated_solver_height {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p∈(acceleratedSolver G ha).value.queries) :
    parameterHeight p≤2^(acceleratedParameterExponent G) := by
  rw [accelerated_solver_trace] at hp
  exact accelerated_actual_query_height G ha p hp

theorem accelerated_solver_finite_costs {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p∈(acceleratedSolver G ha).value.queries) :
    (∀ v,0≤WholeClass.clearedDegreeCost G p.numerator p.denominator v) ∧
    (∀ i,0≤WholeClass.clearedUnselectedCost G p.numerator p.denominator i) ∧
    (∀ i,0≤WholeClass.clearedSelectedCost G p.numerator p.denominator i) := by
  rw [accelerated_solver_trace] at hp
  exact accelerated_query_finite_costs G ha p hp

theorem accelerated_solver_flow_prefix_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (hp : p∈(acceleratedSolver G ha).value.queries)
    (g : Graph (n+1)) (hg : g∈queryFlowGraphs G p)
    (s t : Fin (n+1)) (hst : s≠t) (k : Nat)
    (entries : List (Flow.Entry (Fin (n+1)))) (memory : Flow.QueueMachineMemory (n+1))
    (hr : Flow.QueueFlowPrefix (Cut.directedImage g) s t k entries memory) :
    (∀ a∈entries,signedBitLength (a.amount:Int)≤
      acceleratedParameterExponent G+(G.support.length+n+1).log2+(totalMultiplicity G.support+1).log2+7) ∧
    (∀ a∈Flow.residualArcs entries,signedBitLength (a.capacity:Int)≤
      acceleratedParameterExponent G+(G.support.length+n+1).log2+(totalMultiplicity G.support+1).log2+7) ∧
    signedBitLength (Flow.divergence entries s)≤
      acceleratedParameterExponent G+(G.support.length+n+1).log2+(totalMultiplicity G.support+1).log2+7 := by
  rw [accelerated_solver_trace] at hp
  exact accelerated_all_flow_prefix_bits G ha p hp g hg s t hst k entries memory hr

end Paper2Math.BlossomGraphCost
