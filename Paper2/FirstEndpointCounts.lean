import Paper2.BranchTransformations
import Paper2.UnitWitness
import Paper2.OutputBitBounds

/-!
The manuscript's first-eligible endpoint-edge convention for L1.

Only the L1 constructor changes: it reuses the already proved `omitFirstCopy`
operation on the actual ordered list of crossing support multiplicities. All
other branch count constructors remain literally the established ones. The
source order, the positive multiplicities and the exact L1 domain supply the
first crossing record; no sorting, expanded copies or new optimizer are used.

The new count vector need not equal the predecessor's L1 vector. Its boundary
total, literal unreduced numerator/denominator and endpoint value are identical.
-/

namespace Paper2
namespace FirstEndpoint

/-- Dedicated L1 first-copy omission; other endpoint constructors are unchanged. -/
def counts {n : Nat} (G : CompactInstance n) (j : DensityBranch) (U : Shore n) : List Int :=
  match j with
  | .low1 => omitFirstCopy (graphIntegerCapacities G.support U)
  | .low0 | .high0 | .high1 => branchWitnessCounts G j U

@[simp] theorem counts_low1 {n : Nat} (G : CompactInstance n) (U : Shore n) :
    counts G .low1 U = omitFirstCopy (graphIntegerCapacities G.support U) := rfl

theorem counts_other {n : Nat} (G : CompactInstance n) (j : DensityBranch) (U : Shore n)
    (hj : j ≠ .low1) : counts G j U = branchWitnessCounts G j U := by
  cases j <;> simp_all [counts]

/-- The actual L1 domain supplies a nonempty crossing-coordinate list. -/
theorem low1_boundary_nonempty {n : Nat} (G : CompactInstance n) (U : Shore n)
    (hU : BranchDomain G .low1 U) : graphIntegerCapacities G.support U ≠ [] := by
  intro hnil
  have hs := sum_graph_integer_capacities G.support U
  have hb := hU.2.1
  rw [hnil] at hs
  simp only [List.sum_nil] at hs
  unfold branchB at hb
  omega

/-- Coordinate alignment and multiplicity bounds hold for every constructed list. -/
theorem counts_bounded {n : Nat} (G : CompactInstance n) (j : DensityBranch) (U : Shore n) :
    IntegerBoundaryBounds (counts G j U) (graphIntegerCapacities G.support U) := by
  cases j with
  | low1 =>
      exact omit_first_copy_bounded _ (unit_boundary_capacities_positive G.support U)
  | low0 =>
      exact fillIntegerBoundaryCounts_bounded _ (graph_integer_capacities_nonneg G.support U) _
  | high0 =>
      exact fillIntegerBoundaryCounts_bounded _ (graph_integer_capacities_nonneg G.support U) _
  | high1 =>
      exact fillIntegerBoundaryCounts_bounded _ (graph_integer_capacities_nonneg G.support U) _

/-- The same exact endpoint total is realized in each branch. -/
theorem counts_sum {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    (counts G j U).sum = branchSelectedTotal G j U := by
  cases j with
  | low1 =>
      rw [counts_low1, sum_omit_first_copy _ (low1_boundary_nonempty G U hU),
        sum_graph_integer_capacities]
      rfl
  | low0 => exact (branch_witness_admissible G ha .low0 U hU).2
  | high0 => exact (branch_witness_admissible G ha .high0 U hU).2
  | high1 => exact (branch_witness_admissible G ha .high1 U hU).2

/-- The exact original branch domain gives an admissible first-edge witness. -/
theorem counts_admissible {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    CompactAdmissible G U (counts G j U) := by
  have hf := branch_selected_total_feasible G ha j U hU
  have hs := counts_sum G ha j U hU
  refine ⟨branch_domain_nonempty_shore G j U hU, counts_bounded G j U, ?_, ?_⟩
  · simpa only [hs, branchS] using hf.2.2.1
  · simpa only [hs, branchS] using hf.2.2.2

/-- Full equality of the stored unreduced integer pair, despite changed counts. -/
theorem fraction_eq_previous {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    fractionFromAdmissible G U (counts G j U) (counts_admissible G ha j U hU) =
      fractionFromAdmissible G U (branchWitnessCounts G j U)
        (branch_witness_admissible G ha j U hU).1 := by
  have hs := counts_sum G ha j U hU
  have hp := (branch_witness_admissible G ha j U hU).2
  simp only [fractionFromAdmissible, hs, hp]

theorem counts_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    compactPairDensity G U (counts G j U) = branchOriginalValue G j U := by
  have hs := counts_sum G ha j U hU
  have hp := (branch_witness_admissible G ha j U hU).2
  have he : compactPairDensity G U (counts G j U) =
      compactPairDensity G U (branchWitnessCounts G j U) := by
    unfold compactPairDensity boundaryVectorDensity
    rw [hs, hp]
  exact he.trans (branch_witness_value G ha j U hU)

private theorem boundary_empty_of_no_crossing {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (h : ∀ e ∈ es, edgeCrosses U e = false) : boundaryEdges es U = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      have he := h e (by simp)
      have ht := ih (fun d hd => h d (by simp [hd]))
      simpa [boundaryEdges, he] using ht

/-- A support-order prefix with no crossing edge identifies the exact first
eligible record. Its coordinate alone is decremented. -/
theorem low1_counts_at_first {n : Nat} (G : CompactInstance n) (U : Shore n)
    (before after : List (SupportEdge n)) (e : SupportEdge n)
    (hs : G.support = before ++ e :: after)
    (hb : ∀ d ∈ before, edgeCrosses U d = false)
    (he : edgeCrosses U e = true) :
    counts G .low1 U = ((e.multiplicity : Int)-1) :: graphIntegerCapacities after U := by
  have hp := boundary_empty_of_no_crossing before U hb
  have hboundary : boundaryEdges G.support U = e :: boundaryEdges after U := by
    rw [hs]
    unfold boundaryEdges at hp ⊢
    simp [hp, he]
  simp [counts, graphIntegerCapacities, boundaryCapacities, hboundary, omitFirstCopy]

private theorem first_crossing_decomposition {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (hne : boundaryEdges es U ≠ []) :
    ∃ before e after, es = before ++ e :: after ∧
      (∀ d ∈ before, edgeCrosses U d = false) ∧ edgeCrosses U e = true := by
  induction es with
  | nil => exact False.elim (hne rfl)
  | cons e es ih =>
      cases he : edgeCrosses U e with
      | true => exact ⟨[], e, es, rfl, by simp, he⟩
      | false =>
          have ht : boundaryEdges es U ≠ [] := by
            simpa [boundaryEdges, he] using hne
          obtain ⟨before, d, after, hs, hb, hd⟩ := ih ht
          refine ⟨e :: before, d, after, ?_, ?_, hd⟩
          · simpa using congrArg (List.cons e) hs
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact he
            · exact hb c hc

/-- Feasibility supplies an actual first eligible support record and the exact
count-list identity required by the frozen manuscript convention. -/
theorem low1_first_eligible {n : Nat} (G : CompactInstance n) (U : Shore n)
    (hU : BranchDomain G .low1 U) :
    ∃ before e after, G.support = before ++ e :: after ∧
      (∀ d ∈ before, edgeCrosses U d = false) ∧ edgeCrosses U e = true ∧
      counts G .low1 U = ((e.multiplicity : Int)-1) :: graphIntegerCapacities after U := by
  have hc := low1_boundary_nonempty G U hU
  have hb : boundaryEdges G.support U ≠ [] := by
    intro he
    apply hc
    simp [graphIntegerCapacities, boundaryCapacities, he]
  obtain ⟨before, e, after, hs, hp, he⟩ := first_crossing_decomposition G.support U hb
  exact ⟨before, e, after, hs, hp, he, low1_counts_at_first G U before after e hs hp he⟩

theorem counts_length {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    (counts G j U).length ≤ G.support.length :=
  admissible_count_length_le G U _ (counts_admissible G ha j U hU)

theorem counts_coordinate_bounds {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    ∀ y ∈ counts G j U, ∃ e ∈ boundaryEdges G.support U,
      0 ≤ y ∧ y ≤ (e.multiplicity : Int) :=
  admissible_coordinate_multiplicity_bound G U _ (counts_admissible G ha j U hU)

theorem counts_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    ((counts G j U).map magnitudeBitLength).sum ≤ multiplicityInputBits G.support :=
  admissible_count_bit_sum_le G U _ (counts_admissible G ha j U hU)

theorem output_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    magnitudeBitLength (fractionFromAdmissible G U (counts G j U)
      (counts_admissible G ha j U hU)).numerator ≤ multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (fractionFromAdmissible G U (counts G j U)
      (counts_admissible G ha j U hU)).denominator ≤ multiplicityInputBits G.support+2 :=
  admissible_output_bit_bounds G ha U _ (counts_admissible G ha j U hU)

theorem encoding_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    n+((counts G j U).map magnitudeBitLength).sum+
      magnitudeBitLength (fractionFromAdmissible G U (counts G j U)
        (counts_admissible G ha j U hU)).numerator+
      magnitudeBitLength (fractionFromAdmissible G U (counts G j U)
        (counts_admissible G ha j U hU)).denominator ≤ n+3*multiplicityInputBits G.support+4 :=
  compact_output_encoding_bit_bound G ha U _ (counts_admissible G ha j U hU)

end FirstEndpoint
end Paper2
