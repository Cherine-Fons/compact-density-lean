import Paper2.DegreeSums
import Paper2.FixedShoreTheorem

/-!
The four manuscript branch domains and their exact ratio transformations.

All parameters below are actual compact-graph shore sums. Domain feasibility,
positive denominators, value-preserving compact witnesses, and reversed ratio
orders are proved. These are structural correctness results, not a branch
optimizer implementation or an operation-count theorem.
-/

namespace Paper2

open scoped Rat

inductive DensityBranch where
  | low0 | low1 | high0 | high1
  deriving DecidableEq, Repr

def branchS {n : Nat} (G : CompactInstance n) (U : Shore n) : Int :=
  shoreCapacity G U

def branchB {n : Nat} (G : CompactInstance n) (U : Shore n) : Int :=
  boundaryMultiplicity G.support U

def branchD {n : Nat} (G : CompactInstance n) (U : Shore n) : Int :=
  shoreDegreeSum G.support U

/-- Exactly the four domains stated in the manuscript; no extra side conditions. -/
def BranchDomain {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (U : Shore n) : Prop :=
  match j with
  | .low0 => (branchS G U + branchB G U) % 2 = 1
  | .low1 => (branchS G U + branchB G U) % 2 = 0 ∧
      1 ≤ branchB G U ∧ 0 < branchD G U - branchS G U
  | .high0 => branchS G U % 2 = 1 ∧ 3 ≤ branchS G U
  | .high1 => branchS G U % 2 = 0 ∧ 1 ≤ branchB G U

instance {n : Nat} (G : CompactInstance n) (j : DensityBranch) (U : Shore n) :
    Decidable (BranchDomain G j U) := by
  cases j <;> unfold BranchDomain <;> infer_instance

def branchC {n : Nat} (G : CompactInstance n) (j : DensityBranch) (U : Shore n) : Int :=
  match j with
  | .low0 => branchS G U + branchB G U - 1
  | .low1 => branchS G U + branchB G U - 2
  | .high0 => branchB G U - branchD G U
  | .high1 => branchB G U - branchD G U - 2

def branchH {n : Nat} (G : CompactInstance n) (j : DensityBranch) (U : Shore n) : Int :=
  match j with
  | .low0 => branchD G U + 1 - branchS G U
  | .low1 => branchD G U - branchS G U
  | .high0 => branchS G U - 1
  | .high1 => branchS G U

def branchSelectedTotal {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) : Int :=
  match j with
  | .low0 => branchB G U
  | .low1 => branchB G U - 1
  | .high0 => 0
  | .high1 => 1

/-- The displayed original endpoint ratios, before the transformation. -/
def branchOriginalValue {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) : Rat :=
  match j with
  | .low0 => (branchD G U + branchB G U) /. (branchS G U + branchB G U - 1)
  | .low1 => (branchD G U + branchB G U - 2) /. (branchS G U + branchB G U - 2)
  | .high0 => (branchD G U - branchB G U) /. (branchS G U - 1)
  | .high1 => (branchD G U - branchB G U + 2) /. branchS G U

def branchRatio {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) : Rat :=
  branchC G j U /. branchH G j U

def recoverBranchValue (j : DensityBranch) (rho : Rat) : Rat :=
  match j with
  | .low0 | .low1 => 1 + rho⁻¹
  | .high0 | .high1 => -rho

private theorem zero_capacity_no_selected {n : Nat} (G : CompactInstance n)
    (U : Shore n) (hs : shoreCapacity G U = 0) : ∀ v, U v = false := by
  have hl := selected_vertices_length_le_capacity G U
  have hz : (selectedVertices U).length = 0 := by omega
  have he : selectedVertices U = [] := List.eq_nil_of_length_eq_zero hz
  intro v
  cases hv : U v with
  | false => rfl
  | true =>
    have hm := (mem_selectedVertices U v).mpr hv
    simp [he] at hm

private theorem boundary_zero_of_capacity_zero {n : Nat} (G : CompactInstance n)
    (U : Shore n) (hs : shoreCapacity G U = 0) : boundaryMultiplicity G.support U = 0 := by
  have hu := zero_capacity_no_selected G U hs
  have hall (es : List (SupportEdge n)) : boundaryMultiplicity es U = 0 := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [boundaryMultiplicity, List.map_cons, List.sum_cons] at *
      simpa [edgeBoundaryCount, edgeCrosses, hu] using ih
  exact hall G.support

private theorem nonempty_of_capacity_pos {n : Nat} (G : CompactInstance n)
    (U : Shore n) (hs : 0 < shoreCapacity G U) : shoreNonempty U := by
  unfold shoreCapacity at hs
  obtain ⟨q, hq, _⟩ := List.sum_pos_iff_exists_pos_nat.mp hs
  obtain ⟨v, hv, _⟩ := List.mem_map.mp hq
  exact ⟨v, (mem_selectedVertices U v).mp hv⟩

/-- The actual degree identity, cast to the signed arithmetic used by the branches. -/
theorem branch_degree_identity {n : Nat} (G : CompactInstance n) (U : Shore n) :
    branchD G U = 2 * (internalMultiplicity G.support U : Int) + branchB G U := by
  have h := shore_degree_identity G.support U
  unfold branchD branchB
  omega

/-- Every one of the four stated domains already excludes the empty shore. -/
theorem branch_domain_nonempty_shore {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) (h : BranchDomain G j U) : shoreNonempty U := by
  apply nonempty_of_capacity_pos G U
  by_cases hs : shoreCapacity G U = 0
  · have hb := boundary_zero_of_capacity_zero G U hs
    cases j <;> simp [BranchDomain, branchS, branchB, hs, hb] at h
  · omega

/-- Oddness plus the active condition supplies the omitted L0 feasibility bound. -/
theorem low0_automatic_feasibility {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (h : BranchDomain G .low0 U) :
    3 ≤ branchS G U + branchB G U := by
  have hs := shore_capacity_pos G U (branch_domain_nonempty_shore G .low0 U h)
  have hd := active_shore_capacity_le_degree G ha U
  have hid := branch_degree_identity G U
  by_cases hcap : shoreCapacity G U = 1
  · have he := internal_multiplicity_zero_of_capacity_one G U hcap
    simp only [BranchDomain] at h
    unfold branchS branchB branchD at *
    omega
  · simp only [BranchDomain] at h
    unfold branchS branchB at *
    omega

/-- Strict d-s excludes the degenerate even L1 total two. -/
theorem low1_automatic_feasibility {n : Nat} (G : CompactInstance n)
    (U : Shore n) (h : BranchDomain G .low1 U) :
    4 ≤ branchS G U + branchB G U := by
  have hs := shore_capacity_pos G U (branch_domain_nonempty_shore G .low1 U h)
  have hid := branch_degree_identity G U
  by_cases hcap : shoreCapacity G U = 1
  · have he := internal_multiplicity_zero_of_capacity_one G U hcap
    simp only [BranchDomain] at h
    unfold branchS branchB branchD at *
    omega
  · simp only [BranchDomain] at h
    unfold branchS branchB at *
    omega

/-- All transformed denominators are positive on their exact stated domains. -/
theorem branch_denominator_pos {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n)
    (h : BranchDomain G j U) : 0 < branchH G j U := by
  have hs := shore_capacity_pos G U (branch_domain_nonempty_shore G j U h)
  have hd := active_shore_capacity_le_degree G ha U
  cases j <;> simp only [BranchDomain, branchH] at * <;>
    simp only [branchS, branchD] at * <;> omega

/-- The two reciprocal branches have positive numerators as well. -/
theorem low_branch_numerator_pos {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n)
    (hj : j = .low0 ∨ j = .low1) (h : BranchDomain G j U) :
    0 < branchC G j U := by
  rcases hj with rfl | rfl
  · have hb := low0_automatic_feasibility G ha U h
    simp only [branchC]
    omega
  · have hb := low1_automatic_feasibility G U h
    simp only [branchC]
    omega

/-- Each branch's stated domain gives an admissible selected boundary total. -/
theorem branch_selected_total_feasible {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n)
    (h : BranchDomain G j U) :
    scalarFeasible (branchS G U) (branchB G U) (branchSelectedTotal G j U) := by
  have hs := shore_capacity_pos G U (branch_domain_nonempty_shore G j U h)
  have hb : 0 ≤ branchB G U := by unfold branchB; omega
  cases j with
  | low0 =>
    apply (feasible_at_boundary_iff _ _ hb).mpr
    exact ⟨h, low0_automatic_feasibility G ha U h⟩
  | low1 =>
    apply (feasible_before_boundary_iff _ _).mpr
    exact ⟨h.1, h.2.1, low1_automatic_feasibility G U h⟩
  | high0 =>
    exact (feasible_at_zero_iff _ _ hb).mpr h
  | high1 =>
    apply (feasible_at_one_iff _ _ (by unfold branchS; omega)).mpr
    exact h

/-- Explicit compact witness reconstruction for a feasible transformed shore. -/
def branchWitnessCounts {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) : List Int :=
  fillIntegerBoundaryCounts (graphIntegerCapacities G.support U) (branchSelectedTotal G j U)

theorem branch_witness_admissible {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n)
    (h : BranchDomain G j U) :
    CompactAdmissible G U (branchWitnessCounts G j U) ∧
      (branchWitnessCounts G j U).sum = branchSelectedTotal G j U := by
  have hf := branch_selected_total_feasible G ha j U h
  obtain ⟨hb, hsum⟩ := fill_graph_integer_boundary_counts G.support U
    (branchSelectedTotal G j U) hf.1 hf.2.1
  refine ⟨⟨branch_domain_nonempty_shore G j U h, hb, ?_, ?_⟩, hsum⟩
  · simpa [branchWitnessCounts, hsum, branchS] using hf.2.2.1
  · simpa [branchWitnessCounts, hsum, branchS] using hf.2.2.2

/-- The reconstructed compact pair has exactly the displayed endpoint ratio. -/
theorem branch_witness_value {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n)
    (h : BranchDomain G j U) :
    compactPairDensity G U (branchWitnessCounts G j U) = branchOriginalValue G j U := by
  have hsum := (branch_witness_admissible G ha j U h).2
  unfold compactPairDensity boundaryVectorDensity
  rw [hsum]
  have hd := branch_degree_identity G U
  cases j with
  | low0 => exact density_at_boundary _ _ _ _ hd
  | low1 => exact density_before_boundary _ _ _ _ hd
  | high0 => exact density_at_zero _ _ _ _ hd
  | high1 => exact density_at_one _ _ _ _ hd

private theorem ratio_add_one (c h : Int) (hc : c ≠ 0) :
    (c + h) /. c = 1 + h /. c := by
  have ho : (1 : Rat) = 1 /. 1 := by decide
  rw [ho, Rat.divInt_add_divInt _ _ (by decide) hc]
  simp

/-- Pointwise exact ratio transformation for all four branches. -/
theorem branch_recovery_identity {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U : Shore n)
    (h : BranchDomain G j U) :
    branchOriginalValue G j U = recoverBranchValue j (branchRatio G j U) := by
  cases j with
  | low0 =>
    have hc := low_branch_numerator_pos G ha .low0 U (Or.inl rfl) h
    simp only [branchRatio, recoverBranchValue, Rat.inv_divInt]
    rw [← ratio_add_one _ _ (Int.ne_of_gt hc)]
    simp only [branchOriginalValue, branchC, branchH]
    congr 1 <;> omega
  | low1 =>
    have hc := low_branch_numerator_pos G ha .low1 U (Or.inr rfl) h
    simp only [branchRatio, recoverBranchValue, Rat.inv_divInt]
    rw [← ratio_add_one _ _ (Int.ne_of_gt hc)]
    simp only [branchOriginalValue, branchC, branchH]
    congr 1 <;> omega
  | high0 =>
    simp only [branchOriginalValue, recoverBranchValue, branchRatio, branchC, branchH,
      Rat.neg_divInt]
    congr 1 <;> omega
  | high1 =>
    simp only [branchOriginalValue, recoverBranchValue, branchRatio, branchC, branchH,
      Rat.neg_divInt]
    congr 1 <;> omega

private theorem reciprocal_order (c₁ c₂ h₁ h₂ : Int)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    1 + h₁ /. c₁ ≤ 1 + h₂ /. c₂ ↔ c₂ /. h₂ ≤ c₁ /. h₁ := by
  rw [Rat.add_le_add_left, positive_fractions_le_iff _ _ _ _ hc₁ hc₂,
    positive_fractions_le_iff _ _ _ _ hh₂ hh₁]
  simp [Int.mul_comm]

/-- Original endpoint order is exactly the reverse of transformed-ratio order.
Thus every transformed minimizer, with any tie, is an original maximizer. -/
theorem branch_order_reversal {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U V : Shore n)
    (hU : BranchDomain G j U) (hV : BranchDomain G j V) :
    branchOriginalValue G j U ≤ branchOriginalValue G j V ↔
      branchRatio G j V ≤ branchRatio G j U := by
  rw [branch_recovery_identity G ha j U hU, branch_recovery_identity G ha j V hV]
  cases j with
  | low0 =>
    simp only [recoverBranchValue, branchRatio, Rat.inv_divInt]
    exact reciprocal_order _ _ _ _
      (low_branch_numerator_pos G ha .low0 U (Or.inl rfl) hU)
      (low_branch_numerator_pos G ha .low0 V (Or.inl rfl) hV)
      (branch_denominator_pos G ha .low0 U hU)
      (branch_denominator_pos G ha .low0 V hV)
  | low1 =>
    simp only [recoverBranchValue, branchRatio, Rat.inv_divInt]
    exact reciprocal_order _ _ _ _
      (low_branch_numerator_pos G ha .low1 U (Or.inr rfl) hU)
      (low_branch_numerator_pos G ha .low1 V (Or.inr rfl) hV)
      (branch_denominator_pos G ha .low1 U hU)
      (branch_denominator_pos G ha .low1 V hV)
  | high0 => exact Rat.neg_le_neg_iff
  | high1 => exact Rat.neg_le_neg_iff

/-- The discarded L1 case has ratio one on its genuine feasible domain. -/
theorem low1_equal_degree_value {n : Nat} (G : CompactInstance n) (U : Shore n)
    (hfeas : scalarFeasible (branchS G U) (branchB G U) (branchB G U - 1))
    (heq : branchD G U = branchS G U) : branchOriginalValue G .low1 U = 1 := by
  have hd : 0 < branchS G U + branchB G U - 2 := by
    have h := hfeas.2.2.2
    omega
  simp only [branchOriginalValue, heq]
  exact Rat.divInt_self' (Int.ne_of_gt hd)

/-- The omitted L1 case cannot beat any admissible baseline of value at least one. -/
theorem low1_equal_degree_dominated {n : Nat} (G : CompactInstance n) (U V : Shore n)
    (ys : List Int)
    (hfeas : scalarFeasible (branchS G U) (branchB G U) (branchB G U - 1))
    (heq : branchD G U = branchS G U)
    (hunit : 1 ≤ compactPairDensity G V ys) :
    branchOriginalValue G .low1 U ≤ compactPairDensity G V ys := by
  rw [low1_equal_degree_value G U hfeas heq]
  exact hunit

/-- Cleared residuals have exactly coefficient B on the boundary sum. -/
theorem branch_cleared_residuals {n : Nat} (G : CompactInstance n) (U : Shore n)
    (A B : Int) :
    B * branchC G .low0 U - A * branchH G .low0 U =
      B * branchB G U + (B + A) * branchS G U - A * branchD G U - (B + A) ∧
    B * branchC G .low1 U - A * branchH G .low1 U =
      B * branchB G U + (B + A) * branchS G U - A * branchD G U - 2 * B ∧
    B * branchC G .high0 U - A * branchH G .high0 U =
      B * branchB G U - B * branchD G U - A * branchS G U + A ∧
    B * branchC G .high1 U - A * branchH G .high1 U =
      B * branchB G U - B * branchD G U - A * branchS G U - 2 * B := by
  unfold branchC branchH
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- At every rational parameter the uncleared boundary coefficient is exactly one. -/
theorem branch_rational_residuals {n : Nat} (G : CompactInstance n) (U : Shore n)
    (lambda : Rat) :
    (branchC G .low0 U : Rat) - lambda * (branchH G .low0 U : Rat) =
      (branchB G U : Rat) + (1 + lambda) * (branchS G U : Rat) -
        lambda * (branchD G U : Rat) - (1 + lambda) ∧
    (branchC G .low1 U : Rat) - lambda * (branchH G .low1 U : Rat) =
      (branchB G U : Rat) + (1 + lambda) * (branchS G U : Rat) -
        lambda * (branchD G U : Rat) - 2 ∧
    (branchC G .high0 U : Rat) - lambda * (branchH G .high0 U : Rat) =
      (branchB G U : Rat) - (branchD G U : Rat) -
        lambda * (branchS G U : Rat) + lambda ∧
    (branchC G .high1 U : Rat) - lambda * (branchH G .high1 U : Rat) =
      (branchB G U : Rat) - (branchD G U : Rat) -
        lambda * (branchS G U : Rat) - 2 := by
  simp only [branchC, branchH, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_one]
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

end Paper2
