import Paper2.FlowSolver
import Paper2.FlowQueueMachine

/-!
Unconditional executable directed max-flow and least-minimum-source-cut solver.
The search machine is the actual verified FIFO/epoch/cache implementation; no
unimplemented algorithm or imported max-flow theorem occurs in this facade.
-/

namespace Paper2
namespace Flow

def edmondsKarp {n : Nat} (arcs : List (Arc (Fin n))) (s t : Fin n) :
    Option (SolverOutput (queueSearchMachine n)) :=
  solveFlow (queueSearchMachine n) arcs s t

def edmondsKarpCut {n : Nat} (arcs : List (Arc (Fin n))) (s t : Fin n) : Fin n → Bool :=
  solveCut (queueSearchMachine n) arcs s t

theorem edmonds_karp_success {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) : ∃ out, edmondsKarp arcs s t = some out :=
  solve_flow_success (queueSearchMachine n) arcs s t hst

theorem edmonds_karp_correct {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (out : SolverOutput (queueSearchMachine n))
    (h : edmondsKarp arcs s t = some out) :
    network out.entries = arcs ∧ Conserved out.entries s t ∧
      ¬ ResidualReach out.entries s t ∧ LeastMinimumSourceCut arcs s t out.shore ∧
      divergence out.entries s = (directedCutCapacity arcs out.shore : Int) ∧
      ∃ k, k ≤ augmentationBudget n arcs.length ∧
        AugmentingRun s t (zeroFlow arcs) k out.entries :=
  solve_flow_correct (queueSearchMachine n) arcs s t hst out h

theorem edmonds_karp_least_minimum_cut {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) :
    LeastMinimumSourceCut arcs s t (edmondsKarpCut arcs s t) :=
  solve_cut_least_minimum (queueSearchMachine n) arcs s t hst

theorem edmonds_karp_maximum {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (out : SolverOutput (queueSearchMachine n))
    (h : edmondsKarp arcs s t = some out)
    (other : List (Entry (Fin n))) (hnet : network other = arcs)
    (hc : Conserved other s t) : divergence other s ≤ divergence out.entries s := by
  obtain ⟨_, _, _, hmin, hvalue, _⟩ := edmonds_karp_correct arcs s t hst out h
  have hw := flow_value_le_cut other s t hc out.shore hmin.1.1 hmin.1.2.1
  rw [hnet, ← hvalue] at hw
  exact hw

end Flow
end Paper2
