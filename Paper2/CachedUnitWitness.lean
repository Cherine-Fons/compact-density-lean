import Paper2.CachedInitialShore
import Paper2.InitialUnitWitness

/-!
The complete executable initial witness with supplied cached degrees.

The equality and correctness proofs explicitly require a correct degree table.
The carried count measures inspected vertices only, not all arithmetic or
comparison operations. The full O(n+m) cost theorem remains separate.
-/

namespace Paper2

def initialUnitWitnessFromDegreesWithVisits {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) : Option (CompactPair n) × Nat :=
  let seed := initialFeasibleShoreFromDegreesWithVisits G degrees
  (seed.1.map (fun U => (U, unitBoundaryCounts G U)), seed.2)

def initialUnitWitnessFromDegrees {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) : Option (CompactPair n) :=
  (initialUnitWitnessFromDegreesWithVisits G degrees).1

theorem initial_unit_witness_from_degrees_eq {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hdegrees : ∀ v, degrees v = vertexDegree G.support v) :
    initialUnitWitnessFromDegrees G degrees = initialUnitWitness G := by
  change (initialFeasibleShoreFromDegrees G degrees).map _ = _
  rw [initial_feasible_shore_from_degrees_eq G degrees hdegrees]
  rfl

theorem initial_unit_witness_from_degrees_correct {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v)
    (U : Shore n) (ys : List Int)
    (hresult : initialUnitWitnessFromDegrees G degrees = some (U, ys)) :
    CompactAdmissible G U ys ∧ (1 : Rat) ≤ compactPairDensity G U ys := by
  rw [initial_unit_witness_from_degrees_eq G degrees hdegrees] at hresult
  exact initial_unit_witness_correct G ha U ys hresult

theorem initial_unit_witness_from_degrees_empty_iff {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v) :
    initialUnitWitnessFromDegrees G degrees = none ↔
      ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [initial_unit_witness_from_degrees_eq G degrees hdegrees]
  exact initial_unit_witness_empty_iff G ha

theorem initial_unit_witness_from_degrees_exists {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v)
    (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U ys, initialUnitWitnessFromDegrees G degrees = some (U, ys) ∧
      CompactAdmissible G U ys ∧ (1 : Rat) ≤ compactPairDensity G U ys := by
  rw [initial_unit_witness_from_degrees_eq G degrees hdegrees]
  exact initial_unit_witness_exists G ha hne

/-- Only the number of inspected vertices is carried and bounded here. -/
theorem initial_unit_witness_vertex_visits_le {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) :
    (initialUnitWitnessFromDegreesWithVisits G degrees).2 ≤ n :=
  initial_feasible_shore_vertex_visits_le G degrees

end Paper2
