import Paper2.FlowSolver

/-!
Instrumented RAM execution of the array-backed augmentation loop. SearchCharge
is filled by the concrete FIFO execution; it is not an assumed theorem about an
unimplemented oracle. Conversion charge 20E+20 covers the three entry snapshots,
one final list conversion, the one total-capacity sum and fixed loop bookkeeping.
The remaining charges are returned by the actual indexed routines themselves.
-/

namespace Paper2
namespace Flow

abbrev SearchCharge {n : Nat} (machine : SearchMachine n) :=
  (entries : List (Entry (Fin n))) → Fin n → machine.Memory → Nat

def measuredFlowLoop {n : Nat} (machine : SearchMachine n)
    (searchCharge : SearchCharge machine) (s t : Fin n) :
    Nat → List (Entry (Fin n)) → machine.Memory → Option (SolverOutput machine) × Nat
  | fuel, entries, memory =>
    let searched := machine.run entries s memory
    let searchCost := searchCharge entries s memory
    if searched.1.reached t then
      match fuel with
      | 0 => (none, searchCost + 4)
      | k+1 =>
        let extracted := arrayExtractBack entries.toArray searched.1 s n t []
        match extracted.1 with
        | none => (none, searchCost + 20 * entries.length + 20 + extracted.2)
        | some path =>
          let bottleneckRun := arrayBottleneckCounted entries.toArray
            (capacitySum (network entries) + 1) path
          let updated := arrayAugmentPathCounted entries.toArray path bottleneckRun.1
          let localCost := searchCost + 20 * entries.length + 20 + extracted.2 +
            bottleneckRun.2 + updated.2
          match updated.1 with
          | none => (none, localCost)
          | some middle =>
            let rest := measuredFlowLoop machine searchCharge s t k middle.toList searched.2
            (rest.1, localCost + rest.2)
    else (some ⟨entries, searched.1.reached, searched.2⟩, searchCost + 4)

theorem measured_flow_loop_refines {n : Nat} (machine : SearchMachine n)
    (searchCharge : SearchCharge machine) (s t : Fin n) (fuel : Nat)
    (entries : List (Entry (Fin n))) (memory : machine.Memory) :
    (measuredFlowLoop machine searchCharge s t fuel entries memory).1 =
      flowLoop machine s t fuel entries memory := by
  induction fuel generalizing entries memory with
  | zero =>
    by_cases hr : (machine.run entries s memory).1.reached t = true <;>
      simp [measuredFlowLoop, flowLoop, hr]
  | succ k ih =>
    by_cases hr : (machine.run entries s memory).1.reached t = true
    · simp only [measuredFlowLoop, flowLoop, hr, ite_true]
      cases hp : (arrayExtractBack entries.toArray (machine.run entries s memory).1 s n t []).1 with
      | none => simp [fastPredecessorPath, hp]
      | some path =>
        simp only [fastPredecessorPath, hp]
        cases hu : (arrayAugmentPathCounted entries.toArray path
            (arrayBottleneckCounted entries.toArray (capacitySum (network entries) + 1) path).1).1 with
        | none => simp [fastAugmentPath, fastBottleneck, hu]
        | some middle => simp [fastAugmentPath, fastBottleneck, hu, ih]
    · simp [measuredFlowLoop, flowLoop, hr]

private theorem accepted_array_update {n : Nat} {entries : List (Entry (Fin n))}
    (path : List (Move entries)) (result : List (Entry (Fin n)))
    (h : augmentPath entries path (bottleneck path) = some result) :
    ∃ middle : Array (Entry (Fin n)), middle.toList = result ∧
      (arrayAugmentPathCounted entries.toArray path
        (arrayBottleneckCounted entries.toArray (capacitySum (network entries) + 1) path).1).1 = some middle := by
  have hr := array_augment_path_refines path entries.toArray (bottleneck path)
  simp only [h] at hr
  cases hu : (arrayAugmentPathCounted entries.toArray path (bottleneck path)).1 with
  | none => simp [hu] at hr
  | some middle =>
    refine ⟨middle, ?_, ?_⟩
    · simpa [hu] using hr
    · simpa [array_bottleneck_refines] using hu

/-- The loop's actual counted execution has a support-polynomial bound whenever
the particular concrete search execution has the stated local bound. -/
theorem measured_flow_loop_bound {n : Nat} (machine : SearchMachine n)
    (searchCharge : SearchCharge machine) (C : Nat)
    (hsearch : ∀ entries s memory, machine.good entries memory →
      searchCharge entries s memory ≤ C * (entries.length + 1))
    (s t : Fin n) (fuel : Nat) (entries : List (Entry (Fin n)))
    (memory : machine.Memory) (hgood : machine.good entries memory) :
    (measuredFlowLoop machine searchCharge s t fuel entries memory).2 ≤
      (fuel+1) * ((C+64) * (entries.length+1)) := by
  induction fuel generalizing entries memory with
  | zero =>
    have hs := hsearch entries s memory hgood
    by_cases hr : (machine.run entries s memory).1.reached t = true <;>
      simp [measuredFlowLoop, hr]
    all_goals simp only [Nat.add_mul, Nat.mul_add] at *; omega
  | succ k ih =>
    have hs := hsearch entries s memory hgood
    have hc := machine.run_correct entries s memory hgood
    by_cases hr : (machine.run entries s memory).1.reached t = true
    · obtain ⟨path, result, hp, hvalid, hlen, _, hup, ht⟩ :=
        predecessor_augmentation_exists entries s t _ hc hr
      have hext : (arrayExtractBack entries.toArray (machine.run entries s memory).1 s n t []).1 = some path := by
        rw [array_extract_back_refines]
        exact hp
      obtain ⟨middle, hm, hu⟩ := accepted_array_update path result hup
      have hnet := augment_trace_network _ _ _ _ _ (tight_trace_augmentation _ _ _ _ _ _ ht)
      have hgm := machine.network_transport entries result _ hnet
        (machine.run_good entries s memory hgood)
      have hi := ih result (machine.run entries s memory).2 hgm
      have he : result.length = entries.length := by
        have h := congrArg List.length hnet
        simpa [network] using h
      have hpath : path.length ≤ entries.length := by
        rw [hlen]
        exact predecessor_path_length_le_arcs _ s t hc hr
      have hpred := fast_predecessor_linear_cost _ s t hc hr
      have hmin := array_bottleneck_cost path entries.toArray (capacitySum (network entries)+1)
      have haug := array_augment_path_cost path entries.toArray
        (arrayBottleneckCounted entries.toArray (capacitySum (network entries)+1) path).1
      have hlocal : searchCharge entries s memory + 20*entries.length+20 +
          (arrayExtractBack entries.toArray (machine.run entries s memory).1 s n t []).2 +
          (arrayBottleneckCounted entries.toArray (capacitySum (network entries)+1) path).2 +
          (arrayAugmentPathCounted entries.toArray path
            (arrayBottleneckCounted entries.toArray (capacitySum (network entries)+1) path).1).2 ≤
          (C+64)*(entries.length+1) := by
        simp only [Nat.add_mul, Nat.mul_add] at *
        omega
      simp only [measuredFlowLoop, hr, ite_true, hext, hu, hm]
      rw [he] at hi
      have htotal := Nat.add_le_add hlocal hi
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using htotal
    · have hsmall : searchCharge entries s memory+4 ≤ (C+64)*(entries.length+1) := by
        simp only [Nat.add_mul, Nat.mul_add] at *
        omega
      simp only [measuredFlowLoop, hr]
      exact Nat.le_trans hsmall (Nat.le_mul_of_pos_left _ (by omega))

theorem measured_solve_flow_bound {n : Nat} (machine : SearchMachine n)
    (searchCharge : SearchCharge machine) (C : Nat)
    (hsearch : ∀ entries s memory, machine.good entries memory →
      searchCharge entries s memory ≤ C * (entries.length + 1))
    (arcs : List (Arc (Fin n))) (s t : Fin n) :
    (measuredFlowLoop machine searchCharge s t (augmentationBudget n arcs.length)
      (zeroFlow arcs) (machine.initial arcs)).2 ≤
      (augmentationBudget n arcs.length+1)*((C+64)*(arcs.length+1)) := by
  have h := measured_flow_loop_bound machine searchCharge C hsearch s t
    (augmentationBudget n arcs.length) (zeroFlow arcs) (machine.initial arcs)
    (machine.initial_good arcs)
  simpa only [zeroFlow, List.length_map] using h

/-- The concrete budget expression has the O(N+NE²) form, including E=0.
There is no connectedness assumption or suppression of isolated vertices. -/
theorem flow_budget_polynomial (n E : Nat) (hn : 0 < n) :
    (augmentationBudget n E+1)*(E+1) ≤ 10*(n+n*E*E) := by
  have hE : E ≤ E*E := by
    by_cases he : E = 0
    · simp [he]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  have hEE : E*E ≤ n*(E*E) := Nat.le_mul_of_pos_left _ hn
  have hnE := Nat.mul_le_mul_left n hE
  have hn1 : 1 ≤ n := hn
  have hsmall : E ≤ n*(E*E) := Nat.le_trans hE hEE
  have heq : (augmentationBudget n E+1)*(E+1) =
      2*(n*(E*E)) + 2*(n*E) + 2*(E*E) + 3*E + 1 := by
    simp only [augmentationBudget, Nat.add_mul, Nat.mul_add, Nat.one_mul,
      Nat.mul_one, Nat.mul_assoc]
    grind
  rw [heq]
  simp only [Nat.mul_add, Nat.mul_assoc]
  omega

theorem measured_solve_flow_polynomial {n : Nat} (machine : SearchMachine n)
    (searchCharge : SearchCharge machine) (C : Nat)
    (hsearch : ∀ entries s memory, machine.good entries memory →
      searchCharge entries s memory ≤ C * (entries.length + 1))
    (arcs : List (Arc (Fin n))) (s t : Fin n) :
    (measuredFlowLoop machine searchCharge s t (augmentationBudget n arcs.length)
      (zeroFlow arcs) (machine.initial arcs)).2 ≤
      10*(C+64)*(n+n*arcs.length*arcs.length) := by
  have hb := measured_solve_flow_bound machine searchCharge C hsearch arcs s t
  have hp := flow_budget_polynomial n arcs.length (by have h := s.isLt; omega)
  have hm := Nat.mul_le_mul_left (C+64) hp
  have heq : (C+64)*((augmentationBudget n arcs.length+1)*(arcs.length+1)) =
      (augmentationBudget n arcs.length+1)*((C+64)*(arcs.length+1)) := by
    simp only [Nat.mul_left_comm]
  rw [heq] at hm
  have heq' : (C+64)*(10*(n+n*arcs.length*arcs.length)) =
      10*(C+64)*(n+n*arcs.length*arcs.length) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [heq'] at hm
  exact Nat.le_trans hb hm

end Flow
end Paper2
