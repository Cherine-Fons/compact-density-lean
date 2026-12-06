import Paper2.ActiveEmpty

/-!
An executable initial-shore scan using precomputed vertex degrees.

The supplied degree function is proved equal to the graph degrees when the
correctness theorems are used. The counted scan measures only visited vertices:
it does not price degree lookups, arithmetic, total-Q computation, graph sums,
or witness reconstruction. Its at-most-n visit bound is not the full O(n+m)
arithmetic/comparison bound of the manuscript.
-/

namespace Paper2

/-- Stop at the first successful Boolean predicate, counting inspected entries. -/
def findFirstWithVisits {α : Type} (predicate : α → Bool) : List α → Option α × Nat
  | [] => (none, 0)
  | v :: vs =>
      if predicate v then (some v, 1) else
        let result := findFirstWithVisits predicate vs
        (result.1, result.2 + 1)

theorem find_first_with_visits_value {α : Type} (predicate : α → Bool) (vs : List α) :
    (findFirstWithVisits predicate vs).1 = vs.find? predicate := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases hp : predicate v <;> simp [findFirstWithVisits, List.find?, hp, ih]

theorem find_first_with_visits_bound {α : Type} (predicate : α → Bool) (vs : List α) :
    (findFirstWithVisits predicate vs).2 ≤ vs.length := by
  induction vs with
  | nil => simp [findFirstWithVisits]
  | cons v vs ih =>
    cases hp : predicate v <;>
      simp [findFirstWithVisits, hp] <;> omega

/-- The singleton feasibility test with the supplied cached degree value. -/
def singletonSeedGoodFromDegrees {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (v : Fin n) : Bool :=
  let s : Int := G.capacity v
  let b : Int := degrees v
  let x := lowerEndpoint s
  decide (0 ≤ x ∧ x ≤ b ∧ (s + x) % 2 = 1 ∧ 3 ≤ s + x)

theorem singleton_seed_from_degrees_eq {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hdegrees : ∀ v, degrees v = vertexDegree G.support v)
    (v : Fin n) : singletonSeedGoodFromDegrees G degrees v = singletonSeedGood G v := by
  simp only [singletonSeedGoodFromDegrees, singletonSeedGood, hdegrees]

/-- Cached-degree initial-shore constructor with its vertex-visit count. -/
def initialFeasibleShoreFromDegreesWithVisits {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) : Option (Shore n) × Nat :=
  if totalMultiplicity G.support = 1 then (none, 0) else
    let scan := findFirstWithVisits (singletonSeedGoodFromDegrees G degrees) (List.finRange n)
    match scan.1 with
    | some v => (some (singletonShore v), scan.2)
    | none => (some (firstVerticesShore n 3), scan.2)

/-- The executable initial shore when graph degrees have already been computed. -/
def initialFeasibleShoreFromDegrees {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) : Option (Shore n) :=
  (initialFeasibleShoreFromDegreesWithVisits G degrees).1

/-- Exact refinement of the proved initial-shore constructor under a correct cache. -/
theorem initial_feasible_shore_from_degrees_eq {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hdegrees : ∀ v, degrees v = vertexDegree G.support v) :
    initialFeasibleShoreFromDegrees G degrees = initialFeasibleShore G := by
  have hp : singletonSeedGoodFromDegrees G degrees = singletonSeedGood G :=
    funext (singleton_seed_from_degrees_eq G degrees hdegrees)
  unfold initialFeasibleShoreFromDegrees initialFeasibleShoreFromDegreesWithVisits
    initialFeasibleShore
  rw [hp]
  split
  · rfl
  · dsimp only
    rw [find_first_with_visits_value]
    cases (List.finRange n).find? (singletonSeedGood G) <;> rfl

/-- Only the vertex-visit metric is bounded here, for every supplied cache. -/
theorem initial_feasible_shore_vertex_visits_le {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) :
    (initialFeasibleShoreFromDegreesWithVisits G degrees).2 ≤ n := by
  have hscan := find_first_with_visits_bound
    (singletonSeedGoodFromDegrees G degrees) (List.finRange n)
  simp only [List.length_finRange] at hscan
  unfold initialFeasibleShoreFromDegreesWithVisits
  split
  · simp
  · dsimp only
    split <;> exact hscan

theorem initial_feasible_shore_from_degrees_correct {n : Nat} (G : CompactInstance n)
    (hactive : Active G) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v)
    (U : Shore n) (hU : initialFeasibleShoreFromDegrees G degrees = some U) :
    ∃ ys, CompactAdmissible G U ys := by
  rw [initial_feasible_shore_from_degrees_eq G degrees hdegrees] at hU
  exact initial_feasible_shore_correct G hactive U hU

theorem initial_feasible_shore_from_degrees_empty_iff {n : Nat}
    (G : CompactInstance n) (hactive : Active G) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v) :
    initialFeasibleShoreFromDegrees G degrees = none ↔
      ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [initial_feasible_shore_from_degrees_eq G degrees hdegrees]
  exact initial_feasible_shore_empty_iff G hactive

theorem initial_feasible_shore_from_degrees_exists {n : Nat}
    (G : CompactInstance n) (hactive : Active G) (degrees : Fin n → Nat)
    (hdegrees : ∀ v, degrees v = vertexDegree G.support v)
    (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U, initialFeasibleShoreFromDegrees G degrees = some U ∧
      ∃ ys, CompactAdmissible G U ys := by
  rw [initial_feasible_shore_from_degrees_eq G degrees hdegrees]
  exact initial_feasible_shore_exists G hactive hne

end Paper2
