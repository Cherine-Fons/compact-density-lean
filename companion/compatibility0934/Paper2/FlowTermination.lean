import Paper2.FlowShortestAugmentation
import Paper2.FlowCriticalArcs

/-!
Finite shortest-augmentation runs and unconditional max-flow/min-cut existence.
Every step records an actual successful bottleneck path augmentation. Termination
is first proved with the integral total-capacity budget. This is deliberately not
the magnitude-independent Edmonds--Karp count or a queue-BFS implementation.
-/

namespace Paper2
namespace Flow

inductive AugmentingRun {n : Nat} (s t : Fin n) :
    List (Entry (Fin n)) → Nat → List (Entry (Fin n)) → Prop
  | refl (entries : List (Entry (Fin n))) : AugmentingRun s t entries 0 entries
  | step {entries middle result : List (Entry (Fin n))} {k : Nat}
      (path : List (Move entries)) (valid : IndexedPath entries s path t)
      (shortest : path.length = shortestDistance entries s t)
      (positive : 0 < bottleneck path)
      (update : augmentPath entries path (bottleneck path) = some middle)
      (trace : TightAugmentTrace (shortestDistance entries s) (bottleneck path) entries s middle t)
      (rest : AugmentingRun s t middle k result) : AugmentingRun s t entries (k+1) result

theorem augmenting_run_shortest {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (k : Nat) (h : AugmentingRun s t entries k result) :
    ShortestAugmentRun s t entries result := by
  induction h with
  | refl => exact .refl _
  | step _ _ _ _ _ ht _ ih => exact .step _ ht ih

theorem augmenting_run_network {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (k : Nat) (h : AugmentingRun s t entries k result) :
    network result = network entries := by
  induction h with
  | refl => rfl
  | step _ _ _ _ _ ht _ ih =>
    have haug := tight_trace_augmentation _ _ _ _ _ _ ht
    exact ih.trans (augment_trace_network _ _ _ _ _ haug)

theorem augmenting_run_conserved {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (k : Nat) (hc : Conserved entries s t)
    (h : AugmentingRun s t entries k result) : Conserved result s t := by
  induction h with
  | refl => exact hc
  | step _ _ _ _ _ ht _ ih =>
    exact ih (augment_trace_conserved _ _ _ s t hc (tight_trace_augmentation _ _ _ _ _ _ ht))

/-- Every positive integral augmentation increases value by at least one. -/
theorem augmenting_run_value_growth {n : Nat} (s t : Fin n) (hst : s ≠ t)
    (entries result : List (Entry (Fin n))) (k : Nat) (h : AugmentingRun s t entries k result) :
    divergence entries s + (k : Int) ≤ divergence result s := by
  induction h with
  | refl => simp
  | @step entries middle result k path _ _ hp _ ht _ ih =>
    have hv := augment_trace_source_value (bottleneck path) entries middle s t hst
      (tight_trace_augmentation _ _ _ _ _ _ ht)
    omega

/-- A capacity-dependent bound used only for the first termination proof. -/
theorem zero_start_run_capacity_bound {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (result : List (Entry (Fin n))) (k : Nat)
    (h : AugmentingRun s t (zeroFlow arcs) k result) : k ≤ capacitySum arcs := by
  have hg := augmenting_run_value_growth s t hst _ _ k h
  have hc := augmenting_run_conserved s t _ _ k (zero_flow_conserved arcs s t) h
  have hb := flow_value_le_total result s t hst hc
  have hn := augmenting_run_network s t _ _ k h
  rw [zero_flow_network] at hn
  rw [hn] at hb
  rw [zero_flow_divergence] at hg
  omega

private theorem terminal_from_budget {n : Nat} (fuel : Nat)
    (s t : Fin n) (hst : s ≠ t) (entries : List (Entry (Fin n)))
    (hc : Conserved entries s t) (hpos : 0 ≤ divergence entries s)
    (hbudget : capacitySum (network entries) ≤ (divergence entries s).toNat + fuel) :
    ∃ (result : List (Entry (Fin n))) (k : Nat), k ≤ fuel ∧
      AugmentingRun s t entries k result ∧ Conserved result s t ∧
      ¬ ResidualReach result s t := by
  classical
  induction fuel generalizing entries with
  | zero =>
    by_cases hr : ResidualReach entries s t
    · obtain ⟨path, result, _, _, _, _, _, hn, hc', hv, _⟩ :=
        shortest_augmentation_exists entries s t hst hc hr
      have hb := flow_value_le_total result s t hst hc'
      rw [hn] at hb
      omega
    · exact ⟨entries, 0, Nat.le_refl _, .refl _, hc, hr⟩
  | succ fuel ih =>
    by_cases hr : ResidualReach entries s t
    · obtain ⟨path, middle, hp, hlen, hdelta, hupdate, ht, hn, hcm, hvalue, _⟩ :=
        shortest_augmentation_exists entries s t hst hc hr
      have hposm : 0 ≤ divergence middle s := by omega
      have hbudgetm : capacitySum (network middle) ≤ (divergence middle s).toNat + fuel := by
        rw [hn]
        omega
      obtain ⟨result, k, hk, hrun, hcr, hno⟩ := ih middle hcm hposm hbudgetm
      exact ⟨result, k+1, by omega, .step path hp hlen hdelta hupdate ht hrun, hcr, hno⟩
    · exact ⟨entries, 0, by omega, .refl _, hc, hr⟩

/-- Starting from the actual zero flow, some finite shortest-augmentation run
terminates with no residual source/sink path. No terminal-flow premise is assumed. -/
theorem terminal_shortest_run_exists {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) :
    ∃ (result : List (Entry (Fin n))) (k : Nat), k ≤ capacitySum arcs ∧
      AugmentingRun s t (zeroFlow arcs) k result ∧ network result = arcs ∧
      Conserved result s t ∧ ¬ ResidualReach result s t := by
  obtain ⟨result, k, hk, hrun, hc, hno⟩ := terminal_from_budget (capacitySum arcs) s t hst
    (zeroFlow arcs) (zero_flow_conserved arcs s t) (by simp)
    (by simp)
  refine ⟨result, k, hk, hrun, ?_, hc, hno⟩
  simpa using augmenting_run_network s t _ _ k hrun

/-- Unconditional existence of an exact least minimum source cut, recovered by
the executable residual-search routine from a proved terminal feasible flow. -/
theorem least_minimum_cut_exists {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) :
    ∃ entries : List (Entry (Fin n)), network entries = arcs ∧ Conserved entries s t ∧
      LeastMinimumSourceCut arcs s t (residualSearch entries s) ∧
      divergence entries s = (directedCutCapacity arcs (residualSearch entries s) : Int) := by
  obtain ⟨entries, _, _, _, hn, hc, hno⟩ := terminal_shortest_run_exists arcs s t hst
  have hm := reachable_cut_least_minimum entries s t hc hno
  have hv := reachable_cut_value entries s t hc hno
  rw [← residual_search_eq_reachable, hn] at hm hv
  exact ⟨entries, hn, hc, hm, hv⟩

/-- The same terminal flow dominates every conserved feasible flow on the input
network, proving max-flow/min-cut equality without an imported theorem. -/
theorem maximum_flow_minimum_cut_exists {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) :
    ∃ entries : List (Entry (Fin n)), network entries = arcs ∧ Conserved entries s t ∧
      LeastMinimumSourceCut arcs s t (residualSearch entries s) ∧
      divergence entries s = (directedCutCapacity arcs (residualSearch entries s) : Int) ∧
      ∀ other : List (Entry (Fin n)), network other = arcs → Conserved other s t →
        divergence other s ≤ divergence entries s := by
  obtain ⟨entries, hn, hc, hm, hv⟩ := least_minimum_cut_exists arcs s t hst
  refine ⟨entries, hn, hc, hm, hv, ?_⟩
  intro other hnet hcon
  have hbound := flow_value_le_cut other s t hcon (residualSearch entries s) hm.1.1 hm.1.2.1
  rw [hnet, ← hv] at hbound
  exact hbound

end Flow
end Paper2
