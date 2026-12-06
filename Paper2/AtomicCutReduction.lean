import Paper2.ClearedResidualNetwork
import Paper2.ParityContraction

/-! Full semantic reduction of an atomic cleared residual to a nonnegative,
even-terminal source/sink cut, with exact witness and value recovery. -/
namespace Paper2

def AtomicCutFeasible {n : Nat} (F : AtomicDescriptor n)
    (X : ContractVertex F.inside F.outside → Bool) : Prop :=
  ContractSourceShore X ∧
    contractTerminalCount (atomicCutTerminals F.terminals F.odd F.inside F.outside) X % 2 = 1

def atomicResidualNetwork {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    List (Cut.Edge (ContractVertex F.inside F.outside)) :=
  contractEdges F.inside F.outside (branchResidualNetwork G j A B)

def clearedResidual {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (U : Shore n) : Int :=
  (B : Int)*branchC G j U - A*branchH G j U

theorem atomic_source_cut_descends {n : Nat} (F : AtomicDescriptor n) (U : Shore n)
    (hU : F.Accepts U) : AtomicCutFeasible F (descendShore F.inside F.outside U) := by
  exact ⟨descend_source_shore _ _ _,
    (atomic_parity_descends F.terminals F.odd F.inside F.outside U hU.1 hU.2.1).mp hU⟩

theorem atomic_source_cut_lifts {n : Nat} (F : AtomicDescriptor n)
    (hd : ForcedDisjoint F.inside F.outside)
    (X : ContractVertex F.inside F.outside → Bool) (hX : AtomicCutFeasible F X) :
    F.Accepts (liftShore F.inside F.outside X) :=
  (atomic_parity_lifts F.terminals F.odd F.inside F.outside hd X hX.1).mpr hX.2

theorem atomic_residual_descend_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) (U : Shore n) (hU : F.Accepts U) :
    clearedResidual G j A B U =
      (Cut.capacity (atomicResidualNetwork G j A B F) (descendShore F.inside F.outside U) : Int) -
      (clearedNegativeShift G j A B : Int) + clearedResidualConstant j A B := by
  rw [atomicResidualNetwork, contraction_preserves_cut _ _ _ _ hU.1 hU.2.1]
  exact branch_residual_cut_recovery G j A B U

theorem atomic_residual_lift_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n)
    (X : ContractVertex F.inside F.outside → Bool) (hX : ContractSourceShore X) :
    clearedResidual G j A B (liftShore F.inside F.outside X) =
      (Cut.capacity (atomicResidualNetwork G j A B F) X : Int) -
      (clearedNegativeShift G j A B : Int) + clearedResidualConstant j A B := by
  rw [atomicResidualNetwork, contraction_lift_cut _ _ _ X hX]
  exact branch_residual_cut_recovery G j A B _

/-- A minimum atomic parity cut supplies an actual exact residual minimizer.
The minimizer premise is explicit; this theorem does not assume a cut algorithm. -/
theorem atomic_cut_minimum_gives_residual_minimum {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n)
    (hd : ForcedDisjoint F.inside F.outside)
    (X : ContractVertex F.inside F.outside → Bool) (hX : AtomicCutFeasible F X)
    (hmin : ∀ Y, AtomicCutFeasible F Y →
      Cut.capacity (atomicResidualNetwork G j A B F) X ≤
        Cut.capacity (atomicResidualNetwork G j A B F) Y) :
    F.Accepts (liftShore F.inside F.outside X) ∧
      ∀ U, F.Accepts U → clearedResidual G j A B (liftShore F.inside F.outside X) ≤
        clearedResidual G j A B U := by
  refine ⟨atomic_source_cut_lifts F hd X hX,?_⟩
  intro U hU
  have hm := hmin (descendShore F.inside F.outside U) (atomic_source_cut_descends F U hU)
  have hx := atomic_residual_lift_value G j A B F X hX.1
  have hu := atomic_residual_descend_value G j A B F U hU
  omega

theorem atomic_network_vertex_bound {n : Nat} (F : AtomicDescriptor n) :
    (contractVertices F.inside F.outside).length ≤ n+3 := by
  have h := contracted_vertex_count_le F.inside F.outside
  omega

theorem atomic_network_directed_arc_count {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    (Cut.directedImage (atomicResidualNetwork G j A B F)).length = 2*(G.support.length+n) := by
  rw [Cut.directed_image_length, atomicResidualNetwork, contracted_edge_count,
    branch_residual_edge_count]

end Paper2
