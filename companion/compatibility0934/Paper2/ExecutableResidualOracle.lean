import Paper2.AtomicResidualSolver
import Paper2.FlowSolver
import Paper2.FlowQueueMachine

/-! The concrete FIFO Edmonds--Karp implementation discharges the cut engine
interface. No cut, reachability, flow, or parity-coverage oracle remains assumed. -/
namespace Paper2

def executableCutEngine : LeastCutEngine where
  solve := fun {n} arcs s t => Flow.solveCut (Flow.queueSearchMachine n) arcs s t
  correct := fun arcs s t hst => Flow.solve_cut_least_minimum (Flow.queueSearchMachine _) arcs s t hst

def executableBranchResidual {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) : Option (Shore n) := branchResidualSolve executableCutEngine G j A B

theorem executable_branch_residual_none_iff {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) :
    executableBranchResidual G j A B = none ↔ ¬ ∃ U, BranchDomain G j U :=
  branch_residual_solve_none_iff executableCutEngine G ha j A B

theorem executable_branch_residual_correct {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) (U : Shore n)
    (hU : executableBranchResidual G j A B = some U) :
    BranchDomain G j U ∧ ∀ W, BranchDomain G j W →
      clearedResidual G j A B U ≤ clearedResidual G j A B W :=
  branch_residual_solve_correct executableCutEngine G ha j A B U hU

end Paper2
