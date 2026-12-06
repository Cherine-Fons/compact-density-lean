import Paper2.DegreeSums
import Paper2.GlobalDensity

/-!
The five concrete endpoint cases and their global completeness.
All ratios refer to the actual shore capacity, degrees and edge multiplicities.
This is the structural endpoint theorem, not a branch solver or cost bound.
-/

namespace Paper2

open scoped Rat

/-- The exact L0, L1, H0, H1, H2 list from the manuscript. -/
def EndpointForm {n : Nat} (G : CompactInstance n) (U : Shore n) (ys : List Int) : Prop :=
  let s : Int := shoreCapacity G U
  let b : Int := boundaryMultiplicity G.support U
  ((s + b) % 2 = 1 ∧ 3 ≤ s + b ∧ ys.sum = b) ∨
  ((s + b) % 2 = 0 ∧ 1 ≤ b ∧ 4 ≤ s + b ∧ ys.sum = b - 1) ∨
  (s % 2 = 1 ∧ 3 ≤ s ∧ ys.sum = 0) ∨
  (s % 2 = 0 ∧ 1 ≤ b ∧ ys.sum = 1) ∨
  (s = 1 ∧ 2 ≤ b ∧ ys.sum = 2)

theorem endpoint_form_of_extreme {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys)
    (hext : ys.sum = lowerEndpoint (shoreCapacity G U : Int) ∨
      ys.sum = upperEndpoint (shoreCapacity G U : Int) (boundaryMultiplicity G.support U : Int)) :
    EndpointForm G U ys := by
  have hcap := shore_capacity_pos G U hy.1
  have hs : 1 ≤ (shoreCapacity G U : Int) := by omega
  have hx := fixed_shore_selection_scalar_feasible hy.2
  dsimp [EndpointForm]
  rcases hext with hl | hu
  · rcases lower_endpoint_cases hs hx with h0 | h1 | h2
    · exact Or.inr (Or.inr (Or.inl ⟨h0.1, h0.2.1, hl.trans h0.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1, h1.2.1, hl.trans h1.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2.1, h2.2.1, hl.trans h2.2.2⟩)))
  · rcases upper_endpoint_cases hx with h0 | h1
    · exact Or.inl ⟨h0.1, h0.2.1, hu.trans h0.2.2⟩
    · exact Or.inr (Or.inl ⟨h1.1, h1.2.1, h1.2.2.1, hu.trans h1.2.2.2⟩)

/-- Every admissible pair is dominated by an actual endpoint pair on its own shore. -/
theorem admissible_dominated_by_endpoint {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    ∃ zs, CompactAdmissible G U zs ∧ EndpointForm G U zs ∧
      compactPairDensity G U ys ≤ compactPairDensity G U zs := by
  obtain ⟨zs, hz, hext, hmax⟩ := fixed_shore_endpoint_maximum G U ⟨ys, hy⟩
  exact ⟨zs, hz, endpoint_form_of_extreme G U zs hz hext, hmax ys hy⟩

/-- The global density is attained in the complete five-case endpoint family. -/
theorem global_density_endpoint_attained {n : Nat} (G : CompactInstance n)
    (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U ys, CompactAdmissible G U ys ∧ EndpointForm G U ys ∧
      compactPairDensity G U ys = globalDensity G := by
  obtain ⟨U, ys, hy, hv⟩ := globalDensity_attained G hne
  obtain ⟨zs, hz, hext, hle⟩ := admissible_dominated_by_endpoint G U ys hy
  refine ⟨U, zs, hz, hext, Rat.le_antisymm (globalDensity_dominates G U zs hz) ?_⟩
  simpa only [hv] using hle

theorem compact_density_l0 {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hy : ys.sum = (boundaryMultiplicity G.support U : Int)) :
    compactPairDensity G U ys =
      ((shoreDegreeSum G.support U : Int) + (boundaryMultiplicity G.support U : Int)) /.
        ((shoreCapacity G U : Int) + (boundaryMultiplicity G.support U : Int) - 1) := by
  have hd := shore_degree_identity G.support U
  unfold compactPairDensity boundaryVectorDensity
  rw [hy]
  exact density_at_boundary _ _ _ _ (by omega)

theorem compact_density_l1 {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hy : ys.sum = (boundaryMultiplicity G.support U : Int) - 1) :
    compactPairDensity G U ys =
      ((shoreDegreeSum G.support U : Int) + (boundaryMultiplicity G.support U : Int) - 2) /.
        ((shoreCapacity G U : Int) + (boundaryMultiplicity G.support U : Int) - 2) := by
  have hd := shore_degree_identity G.support U
  unfold compactPairDensity boundaryVectorDensity
  rw [hy]
  exact density_before_boundary _ _ _ _ (by omega)

theorem compact_density_h0 {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hy : ys.sum = 0) :
    compactPairDensity G U ys =
      ((shoreDegreeSum G.support U : Int) - (boundaryMultiplicity G.support U : Int)) /.
        ((shoreCapacity G U : Int) - 1) := by
  have hd := shore_degree_identity G.support U
  unfold compactPairDensity boundaryVectorDensity
  rw [hy]
  exact density_at_zero _ _ _ _ (by omega)

theorem compact_density_h1 {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hy : ys.sum = 1) :
    compactPairDensity G U ys =
      ((shoreDegreeSum G.support U : Int) - (boundaryMultiplicity G.support U : Int) + 2) /.
        (shoreCapacity G U : Int) := by
  have hd := shore_degree_identity G.support U
  unfold compactPairDensity boundaryVectorDensity
  rw [hy]
  exact density_at_one _ _ _ _ (by omega)

end Paper2
