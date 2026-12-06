import Paper2.OracleForcedCost

/-! Fully instrumented ordinary-pair parity selection. The returned counted shore
retains the actual single-contraction lookup routine of its selected pair. -/

namespace Paper2
namespace OracleRAM

def ordinaryCandidatesCounted {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) :
    List (CountedShore n) × Nat :=
  filterMapCounted (fun p : Fin n × Fin n => forcedCutCounted es (p.1::I) (p.2::O)) (GR.orderedPairs n)

theorem ordinary_candidates_counted_value {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) :
    (ordinaryCandidatesCounted es I O).1.map shoreValue =
      GR.pairCandidates (ordinaryCutOracle executableCutEngine es I O) := by
  simp only [ordinaryCandidatesCounted, filter_map_counted_value, List.map_filterMap]
  simp only [forced_cut_counted_value, GR.pairCandidates, ordinaryCutOracle]

theorem ordinary_candidates_counted_length {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) : (ordinaryCandidatesCounted es I O).1.length ≤ n*n := by
  unfold ordinaryCandidatesCounted
  rw [filter_map_counted_value]
  have h := List.length_filterMap_le
    (fun p : Fin n × Fin n => (forcedCutCounted es (p.1::I) (p.2::O)).1) (GR.orderedPairs n)
  simpa only [GR.ordered_pairs_length] using h

theorem ordinary_candidates_counted_lookup {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) (U : CountedShore n) (hU : U ∈ (ordinaryCandidatesCounted es I O).1) :
    ∀ v, (U v).2 ≤ ordinaryQueryBudget n (I.length+O.length+2) := by
  rw [ordinaryCandidatesCounted, filter_map_counted_value] at hU
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hU
  have h := forced_cut_counted_lookup es (p.1::I) (p.2::O) U hp
  simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def cutScoreCounted {n : Nat} (es : List (Cut.Edge (Fin n))) (U : CountedShore n) : Int × Nat :=
  let result := cutCounted U es
  ((result.1 : Int), result.2)

theorem cut_score_counted_value {n : Nat} (es : List (Cut.Edge (Fin n))) (U : CountedShore n) :
    (cutScoreCounted es U).1 = GR.cutObjective es (shoreValue U) := by
  simp [cutScoreCounted, cut_counted_value, GR.cutObjective]

def parityCutCounted {n : Nat} (es : List (Cut.Edge (Fin n)))
    (T : CountedShore n) (odd : Bool) (I O : List (Fin n)) : Option (CountedShore n) × Nat :=
  let calls := ordinaryCandidatesCounted es I O
  let filtered := filterCounted (fun U => parityTestCounted T U odd) calls.1
  let chosen := minimumCounted (cutScoreCounted es) filtered.1
  (chosen.1, calls.2+filtered.2+chosen.2+8*n*n+4*n+10)

theorem parity_cut_counted_value {n : Nat} (es : List (Cut.Edge (Fin n)))
    (T : CountedShore n) (odd : Bool) (I O : List (Fin n)) :
    (parityCutCounted es T odd I O).1.map shoreValue =
      parityCutSolver executableCutEngine es (shoreValue T) odd I O := by
  simp only [parityCutCounted, minimum_counted_value, cut_score_counted_value, integer_minimum_map]
  rw [filter_counted_value]
  simp only [parity_test_counted_value]
  have hf : ((ordinaryCandidatesCounted es I O).1.map shoreValue).filter
      (fun U => GR.terminalParity (shoreValue T) U == odd) =
      ((ordinaryCandidatesCounted es I O).1.filter
        (fun U => GR.terminalParity (shoreValue T) (shoreValue U) == odd)).map shoreValue := by
    simpa only [Function.comp_def] using
      (List.filter_map (f := shoreValue) (p := fun U => GR.terminalParity (shoreValue T) U == odd)
        (l := (ordinaryCandidatesCounted es I O).1))
  rw [← hf, ordinary_candidates_counted_value]
  simp only [parityCutSolver, GR.parityOracle, GR.parityCandidates, gr_integer_argmin_eq]

theorem parity_cut_counted_lookup {n : Nat} (es : List (Cut.Edge (Fin n)))
    (T : CountedShore n) (odd : Bool) (I O : List (Fin n))
    (U : CountedShore n) (hU : (parityCutCounted es T odd I O).1 = some U) :
    ∀ v, (U v).2 ≤ ordinaryQueryBudget n (I.length+O.length+2) := by
  have hm : U ∈ (filterCounted (fun X => parityTestCounted T X odd)
      (ordinaryCandidatesCounted es I O).1).1 := by
    apply integer_minimum_mem (fun X => (cutScoreCounted es X).1)
    rw [← minimum_counted_value]
    exact hU
  rw [filter_counted_value] at hm
  exact ordinary_candidates_counted_lookup es I O U (List.mem_filter.mp hm).1

def parityTotalBudget (n m L K : Nat) : Nat :=
  let D := ordinaryQueryBudget n (L+2)
  n*n*(ordinaryTotalBudget n m (L+2)+n*(K+D+8)+2*m*(2*D+8)+40)+4*n+20

theorem parity_cut_counted_charge {n : Nat} (es : List (Cut.Edge (Fin n)))
    (T : CountedShore n) (odd : Bool) (I O : List (Fin n))
    (K : Nat) (hT : ∀ v, (T v).2 ≤ K) :
    (parityCutCounted es T odd I O).2 ≤ parityTotalBudget n es.length (I.length+O.length) K := by
  let D := ordinaryQueryBudget n (I.length+O.length+2)
  let calls := ordinaryCandidatesCounted es I O
  let filtered := filterCounted (fun U => parityTestCounted T U odd) calls.1
  have hcall : calls.2 ≤ n*n*(ordinaryTotalBudget n es.length (I.length+O.length+2)+4)+1 := by
    have h := filter_map_counted_bound
      (fun p : Fin n × Fin n => forcedCutCounted es (p.1::I) (p.2::O)) (GR.orderedPairs n)
      (ordinaryTotalBudget n es.length (I.length+O.length+2))
      (by intro p _; simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using forced_cut_counted_charge es (p.1::I) (p.2::O))
    simpa only [GR.ordered_pairs_length, calls, ordinaryCandidatesCounted] using h
  have hcalllen : calls.1.length ≤ n*n := ordinary_candidates_counted_length es I O
  have hlookup : ∀ U ∈ calls.1, ∀ v, (U v).2 ≤ D :=
    ordinary_candidates_counted_lookup es I O
  have hfilter : filtered.2 ≤ calls.1.length*(n*(K+D+8)+10)+1 := by
    have h := filter_counted_bound (fun U => parityTestCounted T U odd) calls.1
      (n*(K+D+8)+6) (by intro U hU; exact parity_test_counted_bound T U odd D K hT (hlookup U hU))
    simpa only [Nat.add_assoc] using h
  have hfilterlen : filtered.1.length ≤ calls.1.length := by
    rw [show filtered.1 = calls.1.filter (fun U => (parityTestCounted T U odd).1) from
      filter_counted_value _ _]
    exact List.length_filter_le _ _
  have hchosen : (minimumCounted (cutScoreCounted es) filtered.1).2 ≤
      filtered.1.length*(2*(es.length*(2*D+8)+1)+4)+1 := by
    apply minimum_counted_bound
    intro U hU
    rw [show filtered.1 = calls.1.filter (fun U => (parityTestCounted T U odd).1) from
      filter_counted_value _ _] at hU
    exact cut_counted_bound U es D (hlookup U (List.mem_filter.mp hU).1)
  have hfilter' := Nat.mul_le_mul_right (n*(K+D+8)+10) hcalllen
  have hchosen' := Nat.mul_le_mul_right (2*(es.length*(2*D+8)+1)+4)
    (Nat.le_trans hfilterlen hcalllen)
  change calls.2+filtered.2+(minimumCounted (cutScoreCounted es) filtered.1).2+8*n*n+4*n+10 ≤ _
  change _ ≤ n*n*(ordinaryTotalBudget n es.length (I.length+O.length+2)+n*(K+D+8)+2*es.length*(2*D+8)+40)+4*n+20
  simp only [Nat.mul_add, Nat.mul_assoc] at *
  grind

end OracleRAM
end Paper2
