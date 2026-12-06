import Paper2.ActiveEmpty
import Paper2.UnitWitness

/-!
Executable initial compact witness, with active-regime correctness.

The initial shore scan is composed with the explicit full-or-one-omitted count
vector. The result is a feasible lower-bound witness, not an optimum solver.
The semantic vertex-degree calls are not charged by this module; the manuscript's
linear arithmetic/comparison cost remains a separate implementation obligation.
-/

namespace Paper2

def initialUnitWitness {n : Nat} (G : CompactInstance n) : Option (CompactPair n) :=
  (initialFeasibleShore G).map (fun U => (U, unitBoundaryCounts G U))

theorem initial_unit_witness_correct {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (U : Shore n) (ys : List Int)
    (hresult : initialUnitWitness G = some (U, ys)) :
    CompactAdmissible G U ys ∧ (1 : Rat) ≤ compactPairDensity G U ys := by
  cases hstart : initialFeasibleShore G with
  | none => simp [initialUnitWitness, hstart] at hresult
  | some V =>
    have hp : (V, unitBoundaryCounts G V) = (U, ys) := by
      simpa [initialUnitWitness, hstart] using hresult
    cases hp
    have hfeas := initial_feasible_shore_correct G hactive U hstart
    exact ⟨unit_boundary_counts_admissible G U hfeas,
      unit_boundary_counts_at_least_one G hactive U hfeas⟩

theorem initial_unit_witness_empty_iff {n : Nat} (G : CompactInstance n)
    (hactive : Active G) :
    initialUnitWitness G = none ↔ ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [← initial_feasible_shore_empty_iff G hactive]
  simp [initialUnitWitness]

theorem initial_unit_witness_exists {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U ys, initialUnitWitness G = some (U, ys) ∧
      CompactAdmissible G U ys ∧ (1 : Rat) ≤ compactPairDensity G U ys := by
  obtain ⟨U, hU, hfeas⟩ := initial_feasible_shore_exists G hactive hne
  refine ⟨U, unitBoundaryCounts G U, ?_, unit_boundary_counts_admissible G U hfeas,
    unit_boundary_counts_at_least_one G hactive U hfeas⟩
  simp [initialUnitWitness, hU]

/-- Zero detects emptiness only here, with the active hypothesis explicitly supplied. -/
theorem active_density_zero_iff_empty {n : Nat} (G : CompactInstance n)
    (hactive : Active G) :
    globalDensity G = 0 ↔ ¬ ∃ U ys, CompactAdmissible G U ys := by
  constructor
  · intro hzero hne
    have hlower := active_density_at_least_one G hactive hne
    rw [hzero] at hlower
    exact (by decide : ¬ (1 : Rat) ≤ 0) hlower
  · exact globalDensity_of_empty G

theorem active_density_zero_iff_total_one {n : Nat} (G : CompactInstance n)
    (hactive : Active G) :
    globalDensity G = 0 ↔ totalMultiplicity G.support = 1 := by
  rw [active_density_zero_iff_empty G hactive, active_empty_iff_total_one G hactive]

end Paper2
