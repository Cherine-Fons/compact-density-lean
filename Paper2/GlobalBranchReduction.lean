import Paper2.BranchOptima
import Paper2.EndpointCandidates
import Paper2.InitialUnitWitness

/-!
Completeness of the four transformed branches, the unit baseline and H2.

This composes the actual global endpoint theorem with the four proved branch
transformations. Finite reference optima establish the structural reduction;
they do not implement the manuscript's efficient residual oracle or solver.
-/

namespace Paper2

/-- An endpoint either has the discarded value one, belongs to an exact transformed
branch with its original value, or is the exceptional H2 value two. -/
theorem endpoint_branch_classification {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (ys : List Int)
    (hy : CompactAdmissible G U ys) (he : EndpointForm G U ys) :
    compactPairDensity G U ys = 1 ∨
    (∃ j, BranchDomain G j U ∧ compactPairDensity G U ys = branchOriginalValue G j U) ∨
    (shoreCapacity G U = 1 ∧ 2 ≤ boundaryMultiplicity G.support U ∧
      ys.sum = 2 ∧ compactPairDensity G U ys = 2) := by
  rcases he with h0 | h1 | h2 | h3 | h4
  · refine Or.inr (Or.inl ⟨.low0, h0.1, ?_⟩)
    exact compact_density_l0 G U ys h0.2.2
  · have hv : compactPairDensity G U ys = branchOriginalValue G .low1 U :=
      compact_density_l1 G U ys h1.2.2.2
    by_cases heq : branchD G U = branchS G U
    · apply Or.inl
      have hf := fixed_shore_selection_scalar_feasible hy.2
      rw [h1.2.2.2] at hf
      exact hv.trans (low1_equal_degree_value G U hf heq)
    · have hd := active_shore_capacity_le_degree G ha U
      have hpos : 0 < branchD G U - branchS G U := by
        unfold branchD branchS at *
        omega
      exact Or.inr (Or.inl ⟨.low1, ⟨h1.1, h1.2.1, hpos⟩, hv⟩)
  · exact Or.inr (Or.inl ⟨.high0, ⟨h2.1, h2.2.1⟩,
      compact_density_h0 G U ys h2.2.2⟩)
  · exact Or.inr (Or.inl ⟨.high1, ⟨h3.1, h3.2.1⟩,
      compact_density_h1 G U ys h3.2.2⟩)
  · have hs : shoreCapacity G U = 1 := by have := h4.1; omega
    have hb : 2 ≤ boundaryMultiplicity G.support U := by have := h4.2.1; omega
    exact Or.inr (Or.inr ⟨hs, hb, h4.2.2, compact_h2_value G U hs ys h4.2.2⟩)

theorem branch_maximum_le_global_density {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    branchMaximum G j ≤ globalDensity G := by
  obtain ⟨U, ys, _, hy, hv⟩ := branch_maximum_has_compact_witness G ha j hne
  rw [← hv]
  exact globalDensity_dominates G U ys hy

/-- Every nonempty active global optimum is one, an attained branch maximum,
or an attained exceptional H2 value. Empty branches are never treated as candidates. -/
theorem global_density_branch_reduction {n : Nat} (G : CompactInstance n)
    (ha : Active G) (hne : ∃ U ys, CompactAdmissible G U ys) :
    globalDensity G = 1 ∨
    (∃ j, (∃ U, BranchDomain G j U) ∧ globalDensity G = branchMaximum G j) ∨
    (∃ U ys, CompactAdmissible G U ys ∧ shoreCapacity G U = 1 ∧
      2 ≤ boundaryMultiplicity G.support U ∧ ys.sum = 2 ∧
      compactPairDensity G U ys = globalDensity G ∧ globalDensity G = 2) := by
  obtain ⟨U, ys, hy, he, hv⟩ := global_density_endpoint_attained G hne
  rcases endpoint_branch_classification G ha U ys hy he with hunit | hbranch | hh2
  · exact Or.inl (hv.symm.trans hunit)
  · obtain ⟨j, hU, hvalue⟩ := hbranch
    have hbranchne : ∃ V, BranchDomain G j V := ⟨U, hU⟩
    obtain ⟨_, _, _, hmax⟩ := branch_maximum_attained G ha j hbranchne
    have hle : globalDensity G ≤ branchMaximum G j := by
      rw [← hv, hvalue]
      exact hmax U hU
    exact Or.inr (Or.inl ⟨j, hbranchne,
      Rat.le_antisymm hle (branch_maximum_le_global_density G ha j hbranchne)⟩)
  · exact Or.inr (Or.inr ⟨U, ys, hy, hh2.1, hh2.2.1, hh2.2.2.1,
      hv, hv.symm.trans hh2.2.2.2⟩)

/-- Replacing the literal unit candidate by the actual initialized witness does
not change completeness: a returned optimum is attained by the baseline, one
of the four transformed branch maxima, or H2. -/
theorem global_density_initial_branch_reduction {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U₀ : Shore n) (ys₀ : List Int)
    (hinit : initialUnitWitness G = some (U₀, ys₀)) :
    globalDensity G = compactPairDensity G U₀ ys₀ ∨
    (∃ j, (∃ U, BranchDomain G j U) ∧ globalDensity G = branchMaximum G j) ∨
    (∃ U ys, CompactAdmissible G U ys ∧ shoreCapacity G U = 1 ∧
      2 ≤ boundaryMultiplicity G.support U ∧ ys.sum = 2 ∧
      compactPairDensity G U ys = globalDensity G ∧ globalDensity G = 2) := by
  obtain ⟨hbase, hlower⟩ := initial_unit_witness_correct G ha U₀ ys₀ hinit
  rcases global_density_branch_reduction G ha ⟨U₀, ys₀, hbase⟩ with hu | hb | hh
  · apply Or.inl
    apply Rat.le_antisymm
    · simpa only [hu] using hlower
    · exact globalDensity_dominates G U₀ ys₀ hbase
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr hh)

end Paper2
