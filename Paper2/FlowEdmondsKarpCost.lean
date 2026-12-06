import Paper2.FlowEdmondsKarp
import Paper2.FlowLoopCost
import Paper2.FlowQueueCounts

/-! Complete concrete RAM operation bound, including one-time initialization.
All per-search hypotheses are discharged by the proved FIFO implementation. -/

namespace Paper2
namespace Flow

def edmondsKarpCharge {n : Nat} (arcs : List (Arc (Fin n))) (s t : Fin n) : Nat :=
  queueInitializationCharge arcs +
    (measuredFlowLoop (queueSearchMachine n) queueSearchCharge s t
      (augmentationBudget n arcs.length) (zeroFlow arcs)
      (QueueMachineMemory.initial arcs)).2

theorem edmonds_karp_counted_execution {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) :
    (measuredFlowLoop (queueSearchMachine n) queueSearchCharge s t
      (augmentationBudget n arcs.length) (zeroFlow arcs)
      (QueueMachineMemory.initial arcs)).1 = edmondsKarp arcs s t :=
  measured_flow_loop_refines (queueSearchMachine n) queueSearchCharge s t _ _ _

theorem edmonds_karp_charge_explicit {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) :
    edmondsKarpCharge arcs s t ≤ 200*(n+arcs.length+1) +
      2640*(n+n*arcs.length*arcs.length) := by
  have hs := measured_solve_flow_polynomial (queueSearchMachine n) queueSearchCharge 200
    (fun entries s memory h => queue_machine_linear_charge entries s memory h) arcs s t
  have hi := queue_initialization_linear_charge arcs
  exact Nat.add_le_add hi hs

/-- O(N+NE²) for the actual executable flow algorithm, including E=0,
zero-capacity records, parallel arcs, loops, and arbitrary isolated vertices. -/
theorem edmonds_karp_charge_polynomial {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) :
    edmondsKarpCharge arcs s t ≤ 3240*(n+n*arcs.length*arcs.length) := by
  have hn : 0 < n := by have h := s.isLt; omega
  have hE : arcs.length ≤ arcs.length*arcs.length := by
    by_cases he : arcs.length = 0
    · simp [he]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  have hEE : arcs.length*arcs.length ≤ n*(arcs.length*arcs.length) :=
    Nat.le_mul_of_pos_left _ hn
  have hsmall := Nat.le_trans hE hEE
  have hb := edmonds_karp_charge_explicit arcs s t
  simp only [Nat.mul_assoc] at *
  omega

end Flow
end Paper2
