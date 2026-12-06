import Paper2.FirstEndpointCounts
import Paper2.GlobalSolverCost
import Paper2.StoredShoreCost

/-!
Counted reconstruction with the first-eligible L1 endpoint edge.

The actual ordered boundary list is constructed once. L1 uses the existing
three-operation first-cell omission and shares the unchanged tail. Other
branches retain the existing endpoint/greedy allocation. The outer endpoint
dispatch is charged explicitly. Sharper case bounds absorb that dispatch in
the predecessor's uniform reconstruction budget, so U08's constant is retained.
-/

namespace Paper2
namespace FirstEndpointCost

open UnitCost OracleRAM

/-- Actual boundary construction and a charged endpoint-type dispatch. -/
def counts {n : Nat} (G : CompactInstance n) (j : DensityBranch) (U : CountedShore n) :
    Counted (List Int) :=
  let qs := GlobalCost.boundaryList U G.support
  match j with
  | .low1 =>
      let ys := omitCounted qs.value
      ⟨ys.value, qs.operations+ys.operations+1⟩
  | .low0 | .high0 | .high1 =>
      let t := GlobalCost.endpoint G j U
      let ys := H2Cost.allocate qs.value t.value
      ⟨ys.value, qs.operations+t.operations+ys.operations+1⟩

@[simp] theorem counts_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (U : CountedShore n) :
    (counts G j U).value = FirstEndpoint.counts G j (shoreValue U) := by
  cases j <;> simp [counts, FirstEndpoint.counts, branchWitnessCounts]

/-- No boundary-total scan or generic allocator is needed in the L1 arm. -/
theorem low1_operations {n : Nat} (G : CompactInstance n) (U : CountedShore n)
    (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (counts G .low1 U).operations ≤ G.support.length*(2*D+8)+5 := by
  have hq := GlobalCost.boundary_list_operations U G.support D hU
  have ho := omit_operations_le (GlobalCost.boundaryList U G.support).value
  simp only [counts]
  omega

/-- The charged dispatch fits the established bound. In L0 its exact endpoint
charge saves one operation relative to the old uniform endpoint bound. -/
theorem counts_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (U : CountedShore n) (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (counts G j U).operations ≤ G.support.length*(4*D+25)+8 := by
  have hq := GlobalCost.boundary_list_operations U G.support D hU
  have hb := boundary_counted_bound U G.support D hU
  have hl := GlobalCost.boundary_list_length U G.support
  have ha := H2Cost.allocate_operations (GlobalCost.boundaryList U G.support).value
    (GlobalCost.endpoint G j U).value
  have ho := omit_operations_le (GlobalCost.boundaryList U G.support).value
  cases j <;> simp only [counts, GlobalCost.endpoint] at * <;>
    simp only [Nat.mul_add, Nat.mul_left_comm G.support.length] at * <;> omega

/-- Stored shore access gives the same count-list budget as Checkpoint 10. -/
theorem stored_counts_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (table : Vector Bool n) :
    (counts G j (StoredShoreCost.query table)).operations ≤ 29*G.support.length+8 := by
  have h := counts_operations G j (StoredShoreCost.query table) 1
    (StoredShoreCost.query_read_bound table)
  simpa only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm] using h

/-- Complete local candidate transition with the same final charges as the
successful arm of the established global assembler. -/
def reconstruct {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : CountedShore n) (hU : BranchDomain G j (shoreValue U)) :
    Counted (DensityCandidate G) :=
  let ys := counts G j U
  let hy : CompactAdmissible G (shoreValue U) ys.value := by
    rw [counts_value]
    exact FirstEndpoint.counts_admissible G ha j (shoreValue U) hU
  let result := GlobalCost.candidate G U ys.value hy
  ⟨result.value, ys.operations+result.operations+2⟩

@[simp] theorem reconstruct_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : CountedShore n) (hU : BranchDomain G j (shoreValue U)) :
    (reconstruct G ha j U hU).value =
      candidateFromAdmissible G (shoreValue U) (FirstEndpoint.counts G j (shoreValue U))
        (FirstEndpoint.counts_admissible G ha j (shoreValue U) hU) := by
  simp only [reconstruct, GlobalCost.candidate_value, counts_value]

theorem reconstruct_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : CountedShore n) (hU : BranchDomain G j (shoreValue U))
    (D : Nat) (hD : ∀ v, (U v).2 ≤ D) :
    (reconstruct G ha j U hU).operations ≤
      GlobalCost.reconstructionBudget n G.support.length D := by
  have hc := counts_operations G j U D hD
  have hf := GlobalCost.candidate_operations G U (counts G j U).value
    (by rw [counts_value]; exact FirstEndpoint.counts_admissible G ha j (shoreValue U) hU) D hD
  simp only [reconstruct, GlobalCost.reconstructionBudget]
  simp only [Nat.mul_add, Nat.mul_left_comm G.support.length] at hc hf ⊢
  omega

/-- The local first-edge repair preserves U08's exact linear budget. -/
theorem stored_reconstruct_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    (reconstruct G ha j (StoredShoreCost.query table) hU).operations ≤
      8*n+45*G.support.length+25 := by
  have h := reconstruct_operations G ha j (StoredShoreCost.query table) hU 1
    (StoredShoreCost.query_read_bound table)
  simpa only [GlobalCost.reconstructionBudget, Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm] using h

theorem reconstruct_fraction_eq_previous {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : CountedShore n) (hU : BranchDomain G j (shoreValue U)) :
    (reconstruct G ha j U hU).value.value =
      fractionFromAdmissible G (shoreValue U) (branchWitnessCounts G j (shoreValue U))
        (branch_witness_admissible G ha j (shoreValue U) hU).1 := by
  rw [reconstruct_value]
  exact FirstEndpoint.fraction_eq_previous G ha j (shoreValue U) hU

theorem reconstruct_shore {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : CountedShore n) (hU : BranchDomain G j (shoreValue U)) :
    (reconstruct G ha j U hU).value.shore = shoreValue U := by
  rw [reconstruct_value]
  rfl

theorem reconstruct_counts {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : CountedShore n) (hU : BranchDomain G j (shoreValue U)) :
    (reconstruct G ha j U hU).value.counts = FirstEndpoint.counts G j (shoreValue U) := by
  rw [reconstruct_value]
  rfl

theorem reconstruct_low1_first_eligible {n : Nat} (G : CompactInstance n) (ha : Active G)
    (U : CountedShore n) (hU : BranchDomain G .low1 (shoreValue U)) :
    ∃ before e after, G.support = before ++ e :: after ∧
      (∀ d ∈ before, edgeCrosses (shoreValue U) d = false) ∧
      edgeCrosses (shoreValue U) e = true ∧
      (reconstruct G ha .low1 U hU).value.counts =
        ((e.multiplicity : Int)-1) :: graphIntegerCapacities after (shoreValue U) := by
  rw [reconstruct_counts]
  exact FirstEndpoint.low1_first_eligible G (shoreValue U) hU

end FirstEndpointCost
end Paper2
