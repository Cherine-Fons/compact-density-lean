import Paper2.SignRouting
import Paper2.ClearedResidualBounds

/-! Exact branch-residual recovery from the nonnegative sign-routed network. -/

namespace Paper2

def branchResidualNetwork {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) : List (Cut.Edge (RoutedVertex n)) :=
  signRoutedEdges G B (clearedResidualCoefficient G j A B)

/-- The network's negative-spoke shift is exactly the coefficient-level shift. -/
theorem residual_negative_shift_eq {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    negativeShift (clearedResidualCoefficient G j A B) = clearedNegativeShift G j A B := rfl

/-- Recover the cleared residual with its exact constant, for every shore. -/
theorem branch_residual_cut_recovery {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (U : Shore n) :
    (B : Int) * branchC G j U - A * branchH G j U =
      (Cut.capacity (branchResidualNetwork G j A B) (sourceShore U) : Int) -
      (clearedNegativeShift G j A B : Int) + clearedResidualConstant j A B := by
  have hn := sign_routing_identity G B (clearedResidualCoefficient G j A B) U
  have hr := cleared_residual_vertex_sum G j A B U
  simp only [branchResidualNetwork, signedObjective, modularShoreSum,
    residual_negative_shift_eq, branchB] at *
  omega

/-- Every exact network minimizer over any prescribed shore family is an exact
cleared-residual minimizer, including arbitrary ties. -/
theorem branch_residual_cut_order_iff {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (U W : Shore n) :
    Cut.capacity (branchResidualNetwork G j A B) (sourceShore U) ≤
      Cut.capacity (branchResidualNetwork G j A B) (sourceShore W) ↔
    (B : Int) * branchC G j U - A * branchH G j U ≤
      (B : Int) * branchC G j W - A * branchH G j W := by
  have hu := branch_residual_cut_recovery G j A B U
  have hw := branch_residual_cut_recovery G j A B W
  omega

theorem branch_residual_edge_count {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    (branchResidualNetwork G j A B).length = G.support.length+n :=
  sign_routed_edge_count G B _

theorem branch_residual_directed_count {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    (Cut.directedImage (branchResidualNetwork G j A B)).length = 2*(G.support.length+n) :=
  sign_routed_directed_arc_count G B _

end Paper2
