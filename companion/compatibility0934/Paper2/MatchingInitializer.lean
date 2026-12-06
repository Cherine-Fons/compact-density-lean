import Paper2.MatchingSeed
import Paper2.OracleScalarCost

/-! A measured initializer sharing the cached singleton scan and using the first two matching edges on failure. -/

namespace Paper2.MatchingSeed

open UnitCost OracleRAM
variable {n : Nat}

/-- Store two vertex identifiers. Each later membership query performs two equalities and one disjunction. -/
def pairQuery (a b : Fin n) : CountedShore n := fun w =>
  let left := step (decide (w = a))
  let right := step (decide (w = b))
  let member := step (left.value || right.value)
  (member.value, left.operations + right.operations + member.operations)

@[simp] theorem pair_query_value (a b : SupportEdge n) : shoreValue (pairQuery a.u b.u) = shore a b := by
  funext w
  simp [shoreValue, pairQuery, step, shore]

abbrev Seed (n : Nat) := CountedShore n × List Int

/-- Two list tests, two endpoint reads, two count-list cells, and a constant-size result construction.
The shorter input cannot occur in the active all-unit case of the calling algorithm. -/
def fromFirstTwo : List (SupportEdge n) → Counted (Option (Seed n))
  | a :: b :: _ => ⟨some (pairQuery a.u b.u, [0,1]), 7⟩
  | _ => ⟨none, 2⟩

private theorem first_two_cost (es : List (SupportEdge n)) : (fromFirstTwo es).operations ≤ 7 := by
  cases es with
  | nil => simp [fromFirstTwo]
  | cons e es => cases es <;> simp [fromFirstTwo]

/-- Test Q=1, scan vertices once, then either use the singleton parity step or read the matching pair. -/
def run (G : CompactInstance n) (d : Fin n → Nat) : Counted (Option (Seed n)) :=
  let q := sumQ G.support
  if q.value = 1 then ⟨none, q.operations+2⟩ else
    let found := scan G d (List.finRange n)
    match found.value with
    | some v =>
      let ys := counts G (.singleton v)
      ⟨some ((fun w => ((membership (.singleton v) w).value, (membership (.singleton v) w).operations)), ys.value),
        q.operations+found.operations+ys.operations+4⟩
    | none =>
      let pair := fromFirstTwo G.support
      ⟨pair.value,q.operations+found.operations+pair.operations+3⟩

/-- Includes initial feasibility, singleton tests, all required boundary-list writes, and support reads. -/
theorem run_operations (G : CompactInstance n) (d : Fin n → Nat) :
    (run G d).operations ≤ 23*n+13*G.support.length+16 := by
  have hq := sumQ_operations G.support
  have hf := first_two_cost G.support
  have hv := scan_operations_le G d (List.finRange n)
  simp only [List.length_finRange] at hv
  unfold run
  dsimp only
  split
  · dsimp only; omega
  · split
    · rename_i v _
      have hc := counts_operations_le G (.singleton v)
      dsimp only; omega
    · dsimp only; omega

/-- The exact result on any all-unit nonempty matching, irrespective of the order of the remaining edges. -/
theorem run_matching (G : CompactInstance n) (d : Fin n → Nat) (hd : ∀ v, d v = vertexDegree G.support v)
    (hf : ∀ v, G.capacity v = 1) (hu : ∀ v, vertexDegree G.support v = 1)
    (hq : 2 ≤ totalMultiplicity G.support) (a b : SupportEdge n) (es : List (SupportEdge n))
    (he : G.support = a :: b :: es) : (run G d).value = some (pairQuery a.u b.u,[0,1]) := by
  have hn : (List.finRange n).find? (singletonSeedGoodFromDegrees G d) = none := by
    apply List.find?_eq_none.mpr
    intro v _
    simp [singletonSeedGoodFromDegrees, hf, hd, hu, lowerEndpoint]
  have hq' : totalMultiplicity G.support ≠ 1 := by omega
  simp only [run, sumQ_value, hq', ite_false, scan_value, hn]
  rw [he]
  rfl

/-- Per-result contract: an empty result certifies actual emptiness. Every successful result is
admissible, supplies the requisite lower bound, and provides a measured lookup bounded by three. -/
theorem run_spec (G : CompactInstance n) (ha : Active G) (d : Fin n → Nat)
    (hd : ∀ v, d v = vertexDegree G.support v) :
    match (run G d).value with
    | none => ¬ ∃ U ys, CompactAdmissible G U ys
    | some (U,ys) => CompactAdmissible G (shoreValue U) ys ∧
        (1 : Rat) ≤ compactPairDensity G (shoreValue U) ys ∧ ∀ v, (U v).2 ≤ 3 := by
  have hp : singletonSeedGoodFromDegrees G d = singletonSeedGood G :=
    funext (singleton_seed_from_degrees_eq G d hd)
  unfold run
  simp only [sumQ_value, scan_value, hp]
  by_cases hq : totalMultiplicity G.support = 1
  · simp only [hq, ite_true]
    exact (active_empty_iff_total_one G ha).2 hq
  · simp only [hq, ite_false]
    cases hv : (List.finRange n).find? (singletonSeedGood G) with
    | some v =>
      have hfeas := (singleton_seed_good_iff G v).1 (List.find?_some hv)
      simp only [counts_value]
      exact ⟨unit_boundary_counts_admissible G (singletonShore v) hfeas,
        unit_boundary_counts_at_least_one G ha (singletonShore v) hfeas, fun _ => by exact (by decide : 1 ≤ 3)⟩
    | none =>
      have hno (v : Fin n) (ys : List Int) (hy : CompactAdmissible G (singletonShore v) ys) : False :=
        (List.find?_eq_none.mp hv) v (List.mem_finRange v) ((singleton_seed_good_iff G v).2 ⟨ys,hy⟩)
      have hunit := active_no_singleton_implies_unit_degrees G ha hno
      have hpos := total_multiplicity_pos G
      obtain ⟨a,b,es,he⟩ := first_two_exist G (fun v => (hunit v).2) (by omega)
      have hw := first_two_witness G a b es he (fun v => (hunit v).1) (fun v => (hunit v).2)
      simp only [he, fromFirstTwo, pair_query_value]
      exact ⟨hw.2.2.1, hw.2.2.2 ▸ Rat.le_refl, fun _ => Nat.le_refl 3⟩

end Paper2.MatchingSeed
