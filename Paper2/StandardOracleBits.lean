import Paper2.StandardRunTrace
import Paper2.StandardFlowBitBounds

/-!
Source-faithful bit bounds for Appendix A: the initial integer pair is (C+H,H),
every reset pair is (C,H), and all actual query parameters stay in the same
input-sized envelope independently of the iteration count.
-/
namespace Paper2

theorem initial_standard_parameter_height {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    parameterHeight (initialStandardParameter G ha j U hU) ≤ standardParameterHeightBound G := by
  have hn := shifted_branch_numerator_natAbs_le G ha j U hU
  have hd := branch_h_bounds G ha j U hU
  change max ((branchC G j U + branchH G j U).natAbs + 1)
    ((branchH G j U).toNat + 1) ≤ 5 * totalMultiplicity G.support + 4
  omega

theorem initial_standard_parameter_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    signedBitLength (initialStandardParameter G ha j U hU).numerator ≤
      multiplicityInputBits G.support + 5 ∧
    magnitudeBitLength ((initialStandardParameter G ha j U hU).denominator : Int) ≤
      multiplicityInputBits G.support + 4 :=
  standard_parameter_bits_of_height G _ (initial_standard_parameter_height G ha j U hU)

/-- Every actual query, including feasibility and the exact-zero exit, is small. -/
theorem standard_branch_query_height (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (p : StoredParameter) (hp : p ∈ standardBranchQueriesWithFuel engine G ha j fuel) :
    parameterHeight p ≤ standardParameterHeightBound G := by
  rcases standard_branch_query_parameter_shape engine G ha j fuel p hp with
    rfl | ⟨U,hU,rfl⟩ | ⟨U,hU,rfl⟩
  · exact standard_zero_parameter_height G
  · exact initial_standard_parameter_height G ha j U hU
  · exact standard_reset_parameter_height G ha j U hU

theorem standard_branch_query_parameter_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (p : StoredParameter) (hp : p ∈ standardBranchQueriesWithFuel engine G ha j fuel) :
    signedBitLength p.numerator ≤ multiplicityInputBits G.support + 5 ∧
    magnitudeBitLength (p.denominator : Int) ≤ multiplicityInputBits G.support + 4 :=
  standard_parameter_bits_of_height G p (standard_branch_query_height engine G ha j fuel p hp)

/-- The bound has no factor depending on the number of standard iterations. -/
theorem standard_branch_query_integer_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (p : StoredParameter) (hp : p ∈ standardBranchQueriesWithFuel engine G ha j fuel)
    (z : Int) (hz : z.natAbs ≤ 3 * oracleIntegerBudget G p) :
    signedBitLength z ≤ standardOracleIntegerBits G :=
  standard_oracle_integer_bits_of_height G p
    (standard_branch_query_height engine G ha j fuel p hp) z hz

theorem standard_branch_query_graph_data_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (p : StoredParameter) (hp : p ∈ standardBranchQueriesWithFuel engine G ha j fuel)
    (z : Int) (hz : z.natAbs ≤ 3 * oracleIntegerBudget G p) :
    signedBitLength z ≤ 2 * roundedGraphDataSize G + 10 :=
  Nat.le_trans (standard_branch_query_integer_bits engine G ha j fuel p hp z hz)
    (standard_oracle_integer_bits_graph_data G)

/-- All explicit residual-network quantities at the actual queried parameters. -/
theorem standard_branch_query_residual_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (p : StoredParameter) (hp : p ∈ standardBranchQueriesWithFuel engine G ha j fuel) :
    (∀ v, signedBitLength (clearedResidualCoefficient G j p.numerator p.denominator v) ≤
      standardOracleIntegerBits G) ∧
    signedBitLength (clearedNegativeShift G j p.numerator p.denominator : Int) ≤
      standardOracleIntegerBits G ∧
    signedBitLength (clearedResidualConstant j p.numerator p.denominator) ≤
      standardOracleIntegerBits G ∧
    (∀ U, BranchDomain G j U → signedBitLength
      (clearedResidual G j p.numerator p.denominator U) ≤ standardOracleIntegerBits G) :=
  standard_residual_network_integer_bits G ha j p
    (standard_branch_query_height engine G ha j fuel p hp)

/-- Flow records in every actual ordinary subproblem at an actual loop query. -/
theorem standard_branch_query_flow_prefix_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (p : StoredParameter) (hp : p ∈ standardBranchQueriesWithFuel engine G ha j fuel)
    (F : AtomicDescriptor n)
    (I O : List (Fin (contractEnumeration F.inside F.outside).vertices.length)) :
    let arcs := Cut.directedImage
      (encodedForcedCutEdges (encodedAtomicNetwork G j p.numerator p.denominator F) I O)
    let s := (contractEnumeration I O).encode .source
    let t := (contractEnumeration I O).encode .sink
    ∀ k entries memory, Flow.QueueFlowPrefix arcs s t k entries memory →
      (∀ e ∈ entries, signedBitLength (e.amount : Int) ≤ standardOracleIntegerBits G) ∧
      (∀ a ∈ Flow.residualArcs entries,
        signedBitLength (a.capacity : Int) ≤ standardOracleIntegerBits G) ∧
      signedBitLength (Flow.divergence entries s) ≤ standardOracleIntegerBits G :=
  standard_ordinary_subproblem_flow_prefix_bits G ha j p
    (standard_branch_query_height engine G ha j fuel p hp) F I O

/-- The stored answer appears in the actual query list, so its pair is small. -/
theorem standard_loop_output_parameter_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (U : Shore n)
    (hU : BranchDomain G j U) (out : StoredParameter × BranchPoint G j)
    (hout : standardStoredLoop engine G ha j hne fuel
      (initialStandardParameter G ha j U hU) = some out) :
    signedBitLength out.1.numerator ≤ multiplicityInputBits G.support + 5 ∧
    magnitudeBitLength (out.1.denominator : Int) ≤ multiplicityInputBits G.support + 4 := by
  have hmem := (standard_stored_output_is_queried engine G ha j hne fuel _ out hout).1
  have hshape := standard_loop_query_parameter_shape engine G ha j hne fuel
    (initialStandardParameter G ha j U hU) out.1 hmem
  apply standard_parameter_bits_of_height
  rcases hshape with he | ⟨V,hV,he⟩
  · rw [he]
    exact initial_standard_parameter_height G ha j U hU
  · rw [he]
    exact standard_reset_parameter_height G ha j V hV

/-- Literal integer-pair output of the complete feasibility-plus-loop wrapper. -/
theorem standard_branch_output_parameter_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (fuel : Nat)
    (out : StoredParameter × Shore n)
    (hout : standardBranchSolveWithFuel engine G ha j fuel = some out) :
    signedBitLength out.1.numerator ≤ multiplicityInputBits G.support + 5 ∧
    magnitudeBitLength (out.1.denominator : Int) ≤ multiplicityInputBits G.support + 4 := by
  unfold standardBranchSolveWithFuel at hout
  split at hout
  · cases hout
  · rename_i U hs
    let hU := (branch_residual_solve_correct engine G ha j 0 1 U hs).1
    let hne : ∃ V, BranchDomain G j V := ⟨U,hU⟩
    let p := initialStandardParameter G ha j U hU
    change (standardStoredLoop engine G ha j hne fuel p).map
      (fun answer => (answer.1,answer.2.val)) = some out at hout
    cases hl : standardStoredLoop engine G ha j hne fuel p with
    | none => simp only [hl,Option.map_none] at hout; cases hout
    | some answer =>
      have he : (answer.1,answer.2.val) = out := by
        simpa only [hl,Option.map_some,Option.some.injEq] using hout
      subst out
      exact standard_loop_output_parameter_bits engine G ha j hne fuel U hU answer hl

end Paper2
