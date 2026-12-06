import Paper2.MatchingInitializer

/-! The one-pass singleton convention in Algorithm 3's initial search. -/

namespace Paper2.MatchingSeed
open UnitCost OracleRAM
variable {n : Nat}

/-- Exactly the union of the three sufficient singleton cases in the empty-family proof. -/
theorem singleton_eligible_cases (G : CompactInstance n) (ha : Active G) (v : Fin n) :
    singletonSeedGood G v = true ↔ G.capacity v % 2 = 0 ∨
      (G.capacity v % 2 = 1 ∧ 3 ≤ G.capacity v) ∨ (G.capacity v = 1 ∧ 2 ≤ vertexDegree G.support v) := by
  have hd := ha v
  have hp := G.capacity_pos v
  unfold singletonSeedGood lowerEndpoint
  dsimp only
  split <;> first | split <;> simp only [decide_eq_true_eq] <;> omega | simp only [decide_eq_true_eq] <;> omega

/-- If a feasible singleton exists, the measured run returns the first such vertex in input
order and the unit-witness count vector on its shore. Every preceding singleton is infeasible. -/
theorem run_first_eligible_singleton (G : CompactInstance n) (d : Fin n → Nat)
    (hd : ∀ w, d w = vertexDegree G.support w) (hq : totalMultiplicity G.support ≠ 1)
    (hs : ∃ v ys, CompactAdmissible G (singletonShore v) ys) :
    ∃ v front rest, List.finRange n = front ++ v :: rest ∧
      (∃ ys, CompactAdmissible G (singletonShore v) ys) ∧
      (∀ w ∈ front, ∀ ys, ¬CompactAdmissible G (singletonShore w) ys) ∧
      (run G d).value.map (fun p => (shoreValue p.1,p.2)) =
        some (singletonShore v,unitBoundaryCounts G (singletonShore v)) := by
  have hp : singletonSeedGoodFromDegrees G d = singletonSeedGood G :=
    funext (singleton_seed_from_degrees_eq G d hd)
  cases hscan : (scan G d (List.finRange n)).value with
  | none =>
    rw [scan_value,hp] at hscan
    obtain ⟨v,ys,hy⟩ := hs
    exact False.elim ((List.find?_eq_none.mp hscan) v (List.mem_finRange v)
      ((singleton_seed_good_iff G v).2 ⟨ys,hy⟩))
  | some v =>
    have hfind := hscan
    rw [scan_value,hp] at hfind
    obtain ⟨hv,front,rest,horder,hpre⟩ := List.find?_eq_some_iff_append.mp hfind
    refine ⟨v,front,rest,horder,(singleton_seed_good_iff G v).1 hv,?_,?_⟩
    · intro w hw ys hy
      have hpass := (singleton_seed_good_iff G w).2 ⟨ys,hy⟩
      have hfail := hpre w hw
      simp [hpass] at hfail
    · simp only [run,sumQ_value,hq,ite_false,hscan,counts_value,Option.map_some]
      rfl

/-- One record with two copies. Vertex 0 has unit capacity; vertex 1 has even capacity. -/
def mixedSingletonInput : CompactInstance 2 where
  support := [⟨0,1,by decide,2,by decide⟩]
  support_nonempty := by decide
  support_simple := by decide
  capacity v := if v = 0 then 1 else 2
  capacity_pos := by decide

/-- Distinct valid seeds can have distinct initial scores. The measured vertex-order scan
uses vertex 0 and obtains 2. Giving even vertices global priority would choose vertex 1 and give 1. -/
theorem mixed_singleton_order_fixture :
    Active mixedSingletonInput ∧
    (run mixedSingletonInput (degreeRead (degreeVector mixedSingletonInput))).value.map
      (fun p => ((List.finRange 2).map (shoreValue p.1),p.2)) = some ([true,false],[2]) ∧
    (List.finRange 2).find? (fun v => decide (mixedSingletonInput.capacity v % 2 = 0)) = some 1 ∧
    unitBoundaryCounts mixedSingletonInput (singletonShore 0) = [2] ∧
    unitBoundaryCounts mixedSingletonInput (singletonShore 1) = [1] ∧
    CompactAdmissible mixedSingletonInput (singletonShore 0) [2] ∧
    CompactAdmissible mixedSingletonInput (singletonShore 1) [1] ∧
    compactPairDensity mixedSingletonInput (singletonShore 0) [2] = 2 ∧
    compactPairDensity mixedSingletonInput (singletonShore 1) [1] = 1 := by
  have ha : Active mixedSingletonInput := by unfold Active; decide
  have seed (v : Fin 2) (hv : singletonSeedGood mixedSingletonInput v = true) :=
    unit_boundary_counts_admissible mixedSingletonInput (singletonShore v) ((singleton_seed_good_iff _ _).1 hv)
  have h0 := seed 0 (by decide)
  have h1 := seed 1 (by decide)
  have hc0 : unitBoundaryCounts mixedSingletonInput (singletonShore 0) = [2] := by decide
  have hc1 : unitBoundaryCounts mixedSingletonInput (singletonShore 1) = [1] := by decide
  rw [hc0] at h0
  rw [hc1] at h1
  exact ⟨ha,by decide,by decide,hc0,hc1,h0,h1,by decide,by decide⟩

end Paper2.MatchingSeed
