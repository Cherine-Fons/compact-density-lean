import Paper2.FlowSearchMachine
import Paper2.FlowPredecessor
import Paper2.FlowAugmentationCount
import Paper2.FlowArrayAugmentation
import Paper2.FlowArrayPredecessor

/-!
The executable shortest-augmentation loop. Search state is reused between
iterations, and the terminal search supplies the returned least source shore.
The interface is instantiated separately by the proved FIFO implementation.
-/

namespace Paper2
namespace Flow

structure SolverOutput {n : Nat} (machine : SearchMachine n) where
  entries : List (Entry (Fin n))
  shore : Fin n → Bool
  memory : machine.Memory

def flowLoop {n : Nat} (machine : SearchMachine n) (s t : Fin n) :
    Nat → List (Entry (Fin n)) → machine.Memory → Option (SolverOutput machine)
  | fuel, entries, memory =>
    let searched := machine.run entries s memory
    if searched.1.reached t then
      match fuel with
      | 0 => none
      | k+1 =>
        match fastPredecessorPath searched.1 s t with
        | none => none
        | some path =>
          match fastAugmentPath path (fastBottleneck path) with
          | none => none
          | some middle => flowLoop machine s t k middle searched.2
    else some ⟨entries, searched.1.reached, searched.2⟩

/-- Exhausted fuel would witness one more actual shortest bottleneck step than
the budget permits. Extraction and accepted updates are derived from the search
implementation's proved correctness. -/
theorem flow_loop_failure_run {n : Nat} (machine : SearchMachine n)
    (s t : Fin n) (fuel : Nat) (entries : List (Entry (Fin n)))
    (memory : machine.Memory) (hgood : machine.good entries memory)
    (hfail : flowLoop machine s t fuel entries memory = none) :
    ∃ result, AugmentingRun s t entries (fuel+1) result := by
  induction fuel generalizing entries memory with
  | zero =>
    have hc := machine.run_correct entries s memory hgood
    by_cases hr : (machine.run entries s memory).1.reached t = true
    · obtain ⟨path, result, _, hp, hlen, hpos, hup, ht⟩ :=
        predecessor_augmentation_exists entries s t _ hc hr
      exact ⟨result, .step path hp hlen hpos hup ht (.refl _)⟩
    · simp [flowLoop, hr] at hfail
  | succ fuel ih =>
    have hc := machine.run_correct entries s memory hgood
    by_cases hr : (machine.run entries s memory).1.reached t = true
    · obtain ⟨path, middle, hpath, hp, hlen, hpos, hup, ht⟩ :=
        predecessor_augmentation_exists entries s t _ hc hr
      have hn := augment_trace_network _ _ _ _ _ (tight_trace_augmentation _ _ _ _ _ _ ht)
      have hgm := machine.network_transport entries middle _ hn
        (machine.run_good entries s memory hgood)
      have hfm : flowLoop machine s t fuel middle (machine.run entries s memory).2 = none := by
        simpa [flowLoop, hr, hpath, hup] using hfail
      obtain ⟨result, hrun⟩ := ih middle _ hgm hfm
      exact ⟨result, .step path hp hlen hpos hup ht hrun⟩
    · simp [flowLoop, hr] at hfail

private theorem search_shore_eq_reachable {n : Nat}
    (entries : List (Entry (Fin n))) (s : Fin n) (r : SearchResult entries)
    (hc : SearchCorrect entries s r) : r.reached = reachableShore entries s := by
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [hc.1 v, reachable_shore_true_iff]

/-- Every successful execution is a real shortest-augmentation run ending in a
terminal residual graph; its returned shore is exactly residual reachability. -/
theorem flow_loop_success {n : Nat} (machine : SearchMachine n)
    (s t : Fin n) (fuel : Nat) (entries : List (Entry (Fin n)))
    (memory : machine.Memory) (hgood : machine.good entries memory)
    (out : SolverOutput machine)
    (hsuccess : flowLoop machine s t fuel entries memory = some out) :
    ∃ k, k ≤ fuel ∧ AugmentingRun s t entries k out.entries ∧
      ¬ ResidualReach out.entries s t ∧
      out.shore = reachableShore out.entries s ∧ machine.good out.entries out.memory := by
  induction fuel generalizing entries memory out with
  | zero =>
    have hc := machine.run_correct entries s memory hgood
    by_cases hr : (machine.run entries s memory).1.reached t = true
    · simp [flowLoop, hr] at hsuccess
    · have ho : (⟨entries, (machine.run entries s memory).1.reached,
          (machine.run entries s memory).2⟩ : SolverOutput machine) = out := by
        simpa [flowLoop, hr] using hsuccess
      subst out
      refine ⟨0, Nat.le_refl _, .refl _, ?_, ?_, machine.run_good entries s memory hgood⟩
      · exact fun h => hr ((hc.1 t).mpr h)
      · exact search_shore_eq_reachable entries s _ hc
  | succ fuel ih =>
    have hc := machine.run_correct entries s memory hgood
    by_cases hr : (machine.run entries s memory).1.reached t = true
    · obtain ⟨path, middle, hpath, hp, hlen, hpos, hup, ht⟩ :=
        predecessor_augmentation_exists entries s t _ hc hr
      have hn := augment_trace_network _ _ _ _ _ (tight_trace_augmentation _ _ _ _ _ _ ht)
      have hgm := machine.network_transport entries middle _ hn
        (machine.run_good entries s memory hgood)
      have hsm : flowLoop machine s t fuel middle (machine.run entries s memory).2 = some out := by
        simpa [flowLoop, hr, hpath, hup] using hsuccess
      obtain ⟨k, hk, hrun, hno, hshore, hgo⟩ := ih middle _ hgm out hsm
      exact ⟨k+1, by omega, .step path hp hlen hpos hup ht hrun, hno, hshore, hgo⟩
    · have ho : (⟨entries, (machine.run entries s memory).1.reached,
          (machine.run entries s memory).2⟩ : SolverOutput machine) = out := by
        simpa [flowLoop, hr] using hsuccess
      subst out
      refine ⟨0, by omega, .refl _, ?_, ?_, machine.run_good entries s memory hgood⟩
      · exact fun h => hr ((hc.1 t).mpr h)
      · exact search_shore_eq_reachable entries s _ hc

def augmentationBudget (n edgeCount : Nat) : Nat := edgeCount * (2 * (n+1))

def solveFlow {n : Nat} (machine : SearchMachine n) (arcs : List (Arc (Fin n)))
    (s t : Fin n) : Option (SolverOutput machine) :=
  flowLoop machine s t (augmentationBudget n arcs.length) (zeroFlow arcs) (machine.initial arcs)

/-- The support-only budget suffices for the actual executable loop. -/
theorem solve_flow_success {n : Nat} (machine : SearchMachine n)
    (arcs : List (Arc (Fin n))) (s t : Fin n) (hst : s ≠ t) :
    ∃ out, solveFlow machine arcs s t = some out := by
  cases h : solveFlow machine arcs s t with
  | some out => exact ⟨out, rfl⟩
  | none =>
    obtain ⟨result, hrun⟩ := flow_loop_failure_run machine s t _ _ _
      (machine.initial_good arcs) h
    have hb := augmenting_run_support_bound s t hst _ result _ hrun
    simp only [zeroFlow, List.length_map, augmentationBudget] at hb
    omega

/-- Exact network preservation, feasibility, terminality, least-cut selection,
and max-flow/min-cut equality all hold for the returned executable result. -/
theorem solve_flow_correct {n : Nat} (machine : SearchMachine n)
    (arcs : List (Arc (Fin n))) (s t : Fin n) (_hst : s ≠ t)
    (out : SolverOutput machine) (hsuccess : solveFlow machine arcs s t = some out) :
    network out.entries = arcs ∧ Conserved out.entries s t ∧
      ¬ ResidualReach out.entries s t ∧
      LeastMinimumSourceCut arcs s t out.shore ∧
      divergence out.entries s = (directedCutCapacity arcs out.shore : Int) ∧
      ∃ k, k ≤ augmentationBudget n arcs.length ∧
        AugmentingRun s t (zeroFlow arcs) k out.entries := by
  obtain ⟨k, hk, hrun, hno, hshore, _⟩ := flow_loop_success machine s t _ _ _
    (machine.initial_good arcs) out hsuccess
  have hn : network out.entries = arcs := by
    simpa using augmenting_run_network s t _ _ k hrun
  have hc := augmenting_run_conserved s t _ _ k (zero_flow_conserved arcs s t) hrun
  have hm := reachable_cut_least_minimum out.entries s t hc hno
  have hv := reachable_cut_value out.entries s t hc hno
  rw [hn, ← hshore] at hm hv
  exact ⟨hn, hc, hno, hm, hv, k, hk, hrun⟩

/-- A total executable shore function. Failure is unreachable for distinct
terminals; the value in that branch merely makes the function total. -/
def solveCut {n : Nat} (machine : SearchMachine n) (arcs : List (Arc (Fin n)))
    (s t : Fin n) : Fin n → Bool :=
  match solveFlow machine arcs s t with
  | none => fun v => decide (v = s)
  | some out => out.shore

theorem solve_cut_least_minimum {n : Nat} (machine : SearchMachine n)
    (arcs : List (Arc (Fin n))) (s t : Fin n) (hst : s ≠ t) :
    LeastMinimumSourceCut arcs s t (solveCut machine arcs s t) := by
  obtain ⟨out, hout⟩ := solve_flow_success machine arcs s t hst
  have hc := solve_flow_correct machine arcs s t hst out hout
  simpa [solveCut, hout] using hc.2.2.2.1

end Flow
end Paper2
