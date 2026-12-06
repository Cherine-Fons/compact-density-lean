import Paper2.StoredShoreCost
import Paper2.GlobalSolverCost
import Paper2.OutputBitBounds

/-!
Local reconstruction after a successful branch has delivered an actual stored
shore.  This module instantiates the existing counted scans at their justified
one-operation indexed membership routine; the one-time materialization cost is
kept outside this local budget and is charged by the branch adapter.

The returned counts and literal numerator/denominator refine the established
`branchWitnessCounts` / `candidateFromAdmissible` implementation exactly.  That
allocator is admissible and realizes the endpoint value.  This module does not
assert the manuscript's first-eligible endpoint-edge convention: for L1 the
established left-to-right allocator places the omitted copy on the last positive
boundary coordinate, a separate deterministic-correspondence obligation.
-/

namespace Paper2
namespace StoredWitnessReconstruction

open UnitCost OracleRAM

/-- The exact local budget after the shore has been materialized. -/
def budget (n m : Nat) : Nat := 8*n + 45*m + 25

theorem budget_eq_reconstruction {n m : Nat} :
    budget n m = GlobalCost.reconstructionBudget n m 1 := by
  simp [budget, GlobalCost.reconstructionBudget, Nat.mul_comm]

/-- Both support scans and the compact allocator use the stored membership bits. -/
theorem counts_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (table : Vector Bool n) :
    (GlobalCost.branchCounts G j (StoredShoreCost.query table)).operations ≤
      29*G.support.length + 8 := by
  have h := GlobalCost.branch_counts_operations G j (StoredShoreCost.query table) 1
    (StoredShoreCost.query_read_bound table)
  simpa only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm] using h

/-- Exact evaluation of the two stored integers is linear in graph support size. -/
theorem fraction_operations {n : Nat} (G : CompactInstance n) (table : Vector Bool n)
    (ys : List Int) (hy : CompactAdmissible G (shoreValue (StoredShoreCost.query table)) ys) :
    (GlobalCost.fraction G (StoredShoreCost.query table) ys hy).operations ≤
      8*n + 16*G.support.length + 14 := by
  have h := GlobalCost.fraction_operations G (StoredShoreCost.query table) ys hy 1
    (StoredShoreCost.query_read_bound table)
  simpa only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm] using h

/-- The local successful-branch transition: construct counts, evaluate the
literal fraction, and assemble the result.  The two final charges match the
successful arm of `GlobalCost.branchCandidate`. -/
def reconstruct {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    Counted (DensityCandidate G) :=
  let ys := GlobalCost.branchCounts G j (StoredShoreCost.query table)
  let hy : CompactAdmissible G (shoreValue (StoredShoreCost.query table)) ys.value := by
    rw [GlobalCost.branch_counts_value]
    exact (branch_witness_admissible G ha j (shoreValue (StoredShoreCost.query table)) hU).1
  let result := GlobalCost.candidate G (StoredShoreCost.query table) ys.value hy
  ⟨result.value, ys.operations + result.operations + 2⟩

/-- Refinement is equality of the complete candidate, including the chosen
shore, coordinate list, and unreduced numerator/denominator. -/
@[simp] theorem reconstruct_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    (reconstruct G ha j table hU).value =
      candidateFromAdmissible G (shoreValue (StoredShoreCost.query table))
        (branchWitnessCounts G j (shoreValue (StoredShoreCost.query table)))
        (branch_witness_admissible G ha j (shoreValue (StoredShoreCost.query table)) hU).1 := by
  simp only [reconstruct, GlobalCost.candidate_value, GlobalCost.branch_counts_value]

/-- Explicit O(n+m) local cost, independent of all capacities and multiplicities. -/
theorem reconstruct_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    (reconstruct G ha j table hU).operations ≤ budget n G.support.length := by
  have hc := counts_operations G j table
  have hf := GlobalCost.candidate_operations G (StoredShoreCost.query table)
    (GlobalCost.branchCounts G j (StoredShoreCost.query table)).value
    (by rw [GlobalCost.branch_counts_value]
        exact (branch_witness_admissible G ha j (shoreValue (StoredShoreCost.query table)) hU).1)
    1 (StoredShoreCost.query_read_bound table)
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_comm] at hf
  simp only [reconstruct, budget]
  omega

/-- The named local transition is exactly the successful arm of the global
assembler, including the additive local charge. -/
theorem branch_candidate_stored_return {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : GlobalCost.MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (GlobalCost.semanticBranches solve))
    (j : DensityBranch) (table : Vector Bool n)
    (ht : (solve j).value = some (StoredShoreCost.query table))
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    (GlobalCost.branchCandidate G ha solve hs j).value =
      some (reconstruct G ha j table hU).value ∧
    (GlobalCost.branchCandidate G ha solve hs j).operations =
      (solve j).operations + (reconstruct G ha j table hU).operations := by
  unfold GlobalCost.branchCandidate
  dsimp only
  split
  · rename_i hr
    rw [ht] at hr
    contradiction
  · rename_i U hr
    have hu : U = StoredShoreCost.query table := Option.some.inj (hr.symm.trans ht)
    subst U
    simp only [reconstruct, Nat.add_assoc, and_self]

/-- The original global assembler has the same linear local budget whenever
its branch interface delivers stored shores.  Empty branches are included. -/
theorem branch_candidate_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : GlobalCost.MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (GlobalCost.semanticBranches solve))
    (j : DensityBranch)
    (hstored : ∀ U, (solve j).value = some U →
      ∃ table : Vector Bool n, U = StoredShoreCost.query table) :
    (GlobalCost.branchCandidate G ha solve hs j).operations ≤
      (solve j).operations + budget n G.support.length := by
  rw [budget_eq_reconstruction]
  apply GlobalCost.branch_candidate_operations G ha solve hs j 1
  intro U hU
  obtain ⟨table, rfl⟩ := hstored U hU
  exact StoredShoreCost.query_read_bound table

/-- The reconstructed candidate realizes the prescribed endpoint value. -/
theorem reconstruct_score {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    (reconstruct G ha j table hU).value.score =
      branchOriginalValue G j (shoreValue (StoredShoreCost.query table)) := by
  rw [reconstruct_value]
  change compactPairDensity G (shoreValue (StoredShoreCost.query table))
    (branchWitnessCounts G j (shoreValue (StoredShoreCost.query table))) = _
  exact branch_witness_value G ha j (shoreValue (StoredShoreCost.query table)) hU

/-- Counts are positionally aligned with the crossing support records and each
satisfies its corresponding original multiplicity bound. -/
theorem reconstruct_count_bounds {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    IntegerBoundaryBounds (reconstruct G ha j table hU).value.counts
      (graphIntegerCapacities G.support (reconstruct G ha j table hU).value.shore) :=
  (reconstruct G ha j table hU).value.admissible.2.1

/-- There is one compact coordinate per crossing support edge, hence at most m. -/
theorem reconstruct_count_length {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    (reconstruct G ha j table hU).value.counts.length ≤ G.support.length :=
  admissible_count_length_le G _ _ (reconstruct G ha j table hU).value.admissible

theorem reconstruct_coordinate_bounds {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    ∀ y ∈ (reconstruct G ha j table hU).value.counts,
      ∃ e ∈ boundaryEdges G.support (reconstruct G ha j table hU).value.shore,
        0 ≤ y ∧ y ≤ (e.multiplicity : Int) :=
  admissible_coordinate_multiplicity_bound G _ _
    (reconstruct G ha j table hU).value.admissible

/-- The full coordinate list retains the input multiplicity-bit budget. -/
theorem reconstruct_count_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    ((reconstruct G ha j table hU).value.counts.map magnitudeBitLength).sum ≤
      multiplicityInputBits G.support :=
  admissible_count_bit_sum_le G _ _ (reconstruct G ha j table hU).value.admissible

/-- Bounds concern the actual stored integers, with no quotient reduction or
replacement by a differently scaled rational representation. -/
theorem reconstruct_output_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    magnitudeBitLength (reconstruct G ha j table hU).value.value.numerator ≤
      multiplicityInputBits G.support + 2 ∧
    magnitudeBitLength (reconstruct G ha j table hU).value.value.denominator ≤
      multiplicityInputBits G.support + 2 := by
  rw [reconstruct_value]
  exact admissible_output_bit_bounds G ha _ _
    (branch_witness_admissible G ha j (shoreValue (StoredShoreCost.query table)) hU).1

/-- The shore bitmap, all compact counts, and both exact output integers retain
the established combined encoding budget. -/
theorem reconstruct_encoding_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (table : Vector Bool n)
    (hU : BranchDomain G j (shoreValue (StoredShoreCost.query table))) :
    n + ((reconstruct G ha j table hU).value.counts.map magnitudeBitLength).sum +
      magnitudeBitLength (reconstruct G ha j table hU).value.value.numerator +
      magnitudeBitLength (reconstruct G ha j table hU).value.value.denominator ≤
      n + 3*multiplicityInputBits G.support + 4 := by
  rw [reconstruct_value]
  exact compact_output_encoding_bit_bound G ha _ _
    (branch_witness_admissible G ha j (shoreValue (StoredShoreCost.query table)) hU).1

end StoredWitnessReconstruction
end Paper2
