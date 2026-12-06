import Paper2.BranchTransformations
import Paper2.FiniteSelections

/-!
Finite semantic branch minima and maxima and their exact correspondence.

The reference search enumerates all shores. It is used only to state and prove
existence, attainment, order equivalence and the four max/min formulas. It is
not the manuscript's strongly polynomial branch solver and has no claimed
operation bound.
-/

namespace Paper2

open scoped Rat

/-- Every shore in the exact fixed branch domain. -/
def branchShores {n : Nat} (G : CompactInstance n) (j : DensityBranch) : List (Shore n) :=
  (allShores n).filter (fun U => decide (BranchDomain G j U))

theorem mem_branch_shores {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) : U ∈ branchShores G j ↔ BranchDomain G j U := by
  simp [branchShores, mem_allShores U]

/-- A finite reference minimizer of c/h, implemented as argmax of its negative. -/
def branchBestShore {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) : Option (Shore n) :=
  finiteArgmax (fun U => -branchRatio G j U) (branchShores G j)

theorem branch_best_none_iff {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    branchBestShore G j = none ↔ ¬ ∃ U, BranchDomain G j U := by
  rw [branchBestShore, finiteArgmax_none_iff]
  constructor
  · intro hempty hex
    obtain ⟨U, hU⟩ := hex
    have hm := (mem_branch_shores G j U).mpr hU
    simp [hempty] at hm
  · intro hnone
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro U hU
    exact hnone ⟨U, (mem_branch_shores G j U).mp hU⟩

theorem branch_best_mem {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (U : Shore n) (hbest : branchBestShore G j = some U) : BranchDomain G j U := by
  exact (mem_branch_shores G j U).mp
    (finiteArgmax_mem (fun V => -branchRatio G j V) (branchShores G j) U hbest)

/-- The returned reference shore minimizes c/h over every shore in the domain. -/
theorem branch_best_minimizes {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (U : Shore n) (hbest : branchBestShore G j = some U)
    (V : Shore n) (hV : BranchDomain G j V) : branchRatio G j U ≤ branchRatio G j V := by
  have hm := finiteArgmax_dominates (fun W => -branchRatio G j W)
    (branchShores G j) U hbest V ((mem_branch_shores G j V).mpr hV)
  exact Rat.neg_le_neg_iff.mp hm

/-- The same reference shore maximizes the original endpoint value. -/
theorem branch_best_maximizes {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hbest : branchBestShore G j = some U)
    (V : Shore n) (hV : BranchDomain G j V) :
    branchOriginalValue G j V ≤ branchOriginalValue G j U := by
  exact (branch_order_reversal G ha j V U hV (branch_best_mem G j U hbest)).mpr
    (branch_best_minimizes G j U hbest V hV)

/-- A minimum value; the empty-domain zero is merely a total-function convention. -/
def branchMinimum {n : Nat} (G : CompactInstance n) (j : DensityBranch) : Rat :=
  match branchBestShore G j with
  | none => 0
  | some U => branchRatio G j U

/-- The corresponding original maximum; meaningful as a maximum on nonempty domains. -/
def branchMaximum {n : Nat} (G : CompactInstance n) (j : DensityBranch) : Rat :=
  match branchBestShore G j with
  | none => 0
  | some U => branchOriginalValue G j U

/-- Every nonempty domain has an attained transformed minimum. -/
theorem branch_minimum_attained {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) :
    ∃ U, BranchDomain G j U ∧ branchRatio G j U = branchMinimum G j ∧
      ∀ V, BranchDomain G j V → branchMinimum G j ≤ branchRatio G j V := by
  cases hb : branchBestShore G j with
  | none => exact False.elim ((branch_best_none_iff G j).mp hb hne)
  | some U =>
    refine ⟨U, branch_best_mem G j U hb, ?_, ?_⟩
    · simp [branchMinimum, hb]
    · intro V hV
      simpa [branchMinimum, hb] using branch_best_minimizes G j U hb V hV

/-- The original endpoint maximum is attained, and dominates the entire branch. -/
theorem branch_maximum_attained {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    ∃ U, BranchDomain G j U ∧ branchOriginalValue G j U = branchMaximum G j ∧
      ∀ V, BranchDomain G j V → branchOriginalValue G j V ≤ branchMaximum G j := by
  cases hb : branchBestShore G j with
  | none => exact False.elim ((branch_best_none_iff G j).mp hb hne)
  | some U =>
    refine ⟨U, branch_best_mem G j U hb, ?_, ?_⟩
    · simp [branchMaximum, hb]
    · intro V hV
      simpa [branchMaximum, hb] using branch_best_maximizes G ha j U hb V hV

/-- The branch maximum is exactly recovered from the branch minimum. -/
theorem branch_maximum_from_minimum {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    branchMaximum G j = recoverBranchValue j (branchMinimum G j) := by
  cases hb : branchBestShore G j with
  | none => exact False.elim ((branch_best_none_iff G j).mp hb hne)
  | some U =>
    simpa [branchMaximum, branchMinimum, hb] using
      branch_recovery_identity G ha j U (branch_best_mem G j U hb)

private theorem positive_integer_fraction (c h : Int) (hc : 0 < c) (hh : 0 < h) :
    0 < c /. h := by
  rw [Rat.lt_iff_le_and_not_ge]
  constructor
  · exact (Rat.divInt_nonneg_iff_of_pos_right hh).mpr (Int.le_of_lt hc)
  · intro hle
    have hz : (0 : Rat) = 0 /. 1 := by decide
    rw [hz, positive_fractions_le_iff _ _ _ _ hh (by decide)] at hle
    simp only [Int.mul_one, Int.zero_mul] at hle
    omega

/-- The two reciprocal minima are strictly positive, so their inverses are legitimate. -/
theorem low_branch_minimum_pos {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (hj : j = .low0 ∨ j = .low1)
    (hne : ∃ U, BranchDomain G j U) : 0 < branchMinimum G j := by
  obtain ⟨U, hU, hv, _⟩ := branch_minimum_attained G j hne
  rw [← hv]
  exact positive_integer_fraction _ _
    (low_branch_numerator_pos G ha j U hj hU)
    (branch_denominator_pos G ha j U hU)

/-- Manuscript transform L0: max R = 1 + 1/min(c/h). -/
theorem low0_maximum_formula {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hne : ∃ U, BranchDomain G .low0 U) :
    branchMaximum G .low0 = 1 + (branchMinimum G .low0)⁻¹ :=
  branch_maximum_from_minimum G ha .low0 hne

/-- Manuscript transform L1 on its useful strict-slack domain. -/
theorem low1_maximum_formula {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hne : ∃ U, BranchDomain G .low1 U) :
    branchMaximum G .low1 = 1 + (branchMinimum G .low1)⁻¹ :=
  branch_maximum_from_minimum G ha .low1 hne

/-- Manuscript transform H0: max R = -min(c/h). -/
theorem high0_maximum_formula {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hne : ∃ U, BranchDomain G .high0 U) :
    branchMaximum G .high0 = -branchMinimum G .high0 :=
  branch_maximum_from_minimum G ha .high0 hne

/-- Manuscript transform H1: max R = -min(c/h). -/
theorem high1_maximum_formula {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hne : ∃ U, BranchDomain G .high1 U) :
    branchMaximum G .high1 = -branchMinimum G .high1 :=
  branch_maximum_from_minimum G ha .high1 hne

/-- Any exact transformed minimizer is an exact original maximizer, with no tie rule. -/
theorem branch_minimizer_iff_maximizer {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    (∀ V, BranchDomain G j V → branchRatio G j U ≤ branchRatio G j V) ↔
      (∀ V, BranchDomain G j V → branchOriginalValue G j V ≤ branchOriginalValue G j U) := by
  constructor
  · intro hmin V hV
    exact (branch_order_reversal G ha j V U hV hU).mpr (hmin V hV)
  · intro hmax V hV
    exact (branch_order_reversal G ha j V U hV hU).mp (hmax V hV)

/-- A nonempty transformed branch supplies an actual compact admissible pair at its maximum. -/
theorem branch_maximum_has_compact_witness {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    ∃ U ys, BranchDomain G j U ∧ CompactAdmissible G U ys ∧
      compactPairDensity G U ys = branchMaximum G j := by
  obtain ⟨U, hU, hv, _⟩ := branch_maximum_attained G ha j hne
  exact ⟨U, branchWitnessCounts G j U, hU, (branch_witness_admissible G ha j U hU).1,
    (branch_witness_value G ha j U hU).trans hv⟩

end Paper2
