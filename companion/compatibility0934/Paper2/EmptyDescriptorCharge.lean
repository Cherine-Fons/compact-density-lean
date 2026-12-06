import Paper2.BranchSpecificOperationBound
import Paper2.ClippingExamples

/-! Exact residual-oracle overhead in a branch with no listed families and
positive choices for the four branch factors in the residual operation bound. -/
namespace Paper2
namespace OracleRAM

theorem empty_descriptor_answer_and_charge {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (he : branchAtoms G j = []) :
    branchResidualCounted G j A B = (none,(branchAtomsCounted G j).2+10) := by
  dsimp only [branchResidualCounted]
  rw [branch_atoms_counted_value,he]
  rfl

/-- A zero list length cannot absorb the work of generating and reporting an
empty family list, for any multiplier. -/
theorem empty_descriptor_exact_factor_fails {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B K : Nat) (he : branchAtoms G j = []) :
    K*(branchAtoms G j).length*(n+3)^3*(G.support.length+n)^2 <
      (branchResidualCounted G j A B).2 := by
  rw [empty_descriptor_answer_and_charge G j A B he,he]
  simp

/-- Active degree-tight capacities leave no surplus vertex for branch 1. -/
theorem low1_descriptors_empty_of_tight {n : Nat} (G : CompactInstance n)
    (ht : ∀ v, G.capacity v = vertexDegree G.support v) :
    branchAtoms G .low1 = [] := by
  have hnil : surplusVertices G = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro v h
    have hv := (mem_surplus_vertices G v).mp h
    rw [ht v] at hv
    omega)
  simp [branchAtoms,hnil]

/-- Every support that admits active capacities admits active capacities
with zero branch-1 descriptors, keeping all edges and multiplicities. -/
theorem same_support_can_have_empty_low1 {n : Nat} (G : CompactInstance n) (ha : Active G) :
    ∃ H : CompactInstance n, H.support = G.support ∧ Active H ∧ branchAtoms H .low1 = [] := by
  let H : CompactInstance n := { G with
    capacity := vertexDegree G.support
    capacity_pos := fun v => Nat.lt_of_lt_of_le (G.capacity_pos v) (ha v) }
  exact ⟨H,rfl,fun _ => Nat.le_refl _,low1_descriptors_empty_of_tight H (fun _ => rfl)⟩

/-- Positive per-branch factors suffice simultaneously in the theorem and
their sum stays inside the four-branch dimensional cap. -/
theorem positive_branch_factors {n : Nat} (G : CompactInstance n) :
    ∃ R : DensityBranch → Nat,
      R .low0 = 1 ∧
      (∀ j, 1 ≤ R j ∧ (branchAtoms G j).length ≤ R j ∧
        R j ≤ branchFamilyCarrier n G.support.length j) ∧
      R .low0 + R .low1 + R .high0 + R .high1 ≤ exactAtomicFamilyCarrier n G.support.length ∧
      ∀ j A B, (branchResidualCounted G j A B).2 ≤
        14400000*R j*(n+3)^3*(G.support.length+n)^2 := by
  let R (j : DensityBranch) := max 1 (branchAtoms G j).length
  have hbound (j : DensityBranch) : R j ≤ branchFamilyCarrier n G.support.length j := by
    exact Nat.max_le.mpr ⟨(branch_family_carrier_bounds G j).2,(branch_family_carrier_bounds G j).1⟩
  refine ⟨R,?_,fun j => ⟨Nat.le_max_left _ _,Nat.le_max_right _ _,hbound j⟩,?_,
    fun j A B => branch_residual_zero_safe_family_rate G j A B⟩
  · simp [R,low0_atomic_count]
  · have h := Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (hbound .low0) (hbound .low1)) (hbound .high0))
        (hbound .high1)
    simpa only [branchFamilyCarrier,exactAtomicFamilyCarrier,Nat.add_assoc] using h

/-- A single unit-capacity edge exhibits two empty descriptor lists in an
active input. All other branch counts are recorded as well. -/
theorem unit_edge_descriptor_counts :
    Active unitEdgeCapacityOne ∧
      (branchAtoms unitEdgeCapacityOne .low0).length = 1 ∧
      branchAtoms unitEdgeCapacityOne .low1 = [] ∧
      branchAtoms unitEdgeCapacityOne .high0 = [] ∧
      (branchAtoms unitEdgeCapacityOne .high1).length = 2 := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  unfold Active
  decide

end OracleRAM
end Paper2
