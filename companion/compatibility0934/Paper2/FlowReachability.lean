import Paper2.FlowCuts

/-!
Residual reachability gives the least minimum source shore after a feasible flow
has no residual source-to-sink path. Reachability here is its inductive semantic
relation; a breadth-first implementation and a terminating augmenting loop remain
separate algorithmic obligations.
-/

namespace Paper2
namespace Flow

/-- A minimum directed source/sink cut, including its membership conditions. -/
def MinimumSourceCut (arcs : List (Arc V)) (s t : V) (U : V → Bool) : Prop :=
  U s = true ∧ U t = false ∧
    ∀ W : V → Bool, W s = true → W t = false →
      directedCutCapacity arcs U ≤ directedCutCapacity arcs W

def LeastMinimumSourceCut (arcs : List (Arc V)) (s t : V) (U : V → Bool) : Prop :=
  MinimumSourceCut arcs s t U ∧
    ∀ W, MinimumSourceCut arcs s t W → ∀ v, U v = true → W v = true

/-- Equality in the total weak-duality inequality forces equality at each arc. -/
theorem cut_equality_per_arc (entries : List (Entry V)) (U : V → Bool)
    (heq : cutNetFlow entries U = (directedCutCapacity (network entries) U : Int)) :
    ∀ e ∈ entries, netAcross e U = (arcCutCapacity U e.arc : Int) := by
  induction entries with
  | nil => simp
  | cons e es ih =>
    have hb := net_across_le_capacity e U
    have ht := cut_net_le_capacity es U
    have heq' : netAcross e U + cutNetFlow es U =
        (arcCutCapacity U e.arc : Int) + (directedCutCapacity (network es) U : Int) := by
      simpa only [cutNetFlow, List.map_cons, List.sum_cons, network, directed_cut_cons,
        Int.natCast_add] using heq
    have he : netAcross e U = (arcCutCapacity U e.arc : Int) := by omega
    have hes : cutNetFlow es U = (directedCutCapacity (network es) U : Int) := by omega
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact he
    · exact ih hes a h

/-- A tight cut has no outward residual step. -/
theorem tight_cut_residual_closed (entries : List (Entry V)) (U : V → Bool)
    (heq : cutNetFlow entries U = (directedCutCapacity (network entries) U : Int)) :
    ResidualClosed entries U := by
  intro u v hu hstep
  cases hv : U v with
  | true => rfl
  | false =>
    obtain ⟨e, he, hforward | hreverse⟩ := hstep
    · obtain ⟨htu, hhv, hlt⟩ := hforward
      have h := cut_equality_per_arc entries U heq e he
      have hut : U e.arc.tail = true := htu ▸ hu
      have huh : U e.arc.head = false := hhv ▸ hv
      simp [netAcross, arcCutCapacity, directedCrosses, hut, huh] at h
      omega
    · obtain ⟨hhu, htv, hpos⟩ := hreverse
      have h := cut_equality_per_arc entries U heq e he
      have huh : U e.arc.head = true := hhu ▸ hu
      have hut : U e.arc.tail = false := htv ▸ hv
      simp [netAcross, arcCutCapacity, directedCrosses, hut, huh] at h
      omega

/-- Every residual path from an inside source stays inside a closed shore. -/
theorem residual_reach_inside (entries : List (Entry V)) (s : V) (U : V → Bool)
    (hs : U s = true) (hc : ResidualClosed entries U) (v : V)
    (hr : ResidualReach entries s v) : U v = true := by
  induction hr with
  | source => exact hs
  | next _ hstep ih => exact hc _ _ ih hstep

noncomputable def reachableShore (entries : List (Entry V)) (s : V) : V → Bool := by
  classical
  exact fun v => decide (ResidualReach entries s v)

@[simp] theorem reachable_shore_true_iff (entries : List (Entry V)) (s v : V) :
    reachableShore entries s v = true ↔ ResidualReach entries s v := by
  classical
  simp [reachableShore]

@[simp] theorem reachable_shore_source (entries : List (Entry V)) (s : V) :
    reachableShore entries s s = true :=
  (reachable_shore_true_iff entries s s).mpr .source

theorem reachable_shore_closed (entries : List (Entry V)) (s : V) :
    ResidualClosed entries (reachableShore entries s) := by
  intro u v hu hstep
  exact (reachable_shore_true_iff entries s v).mpr
    (.next ((reachable_shore_true_iff entries s u).mp hu) hstep)

theorem unreachable_sink_outside (entries : List (Entry V)) (s t : V)
    (h : ¬ ResidualReach entries s t) : reachableShore entries s t = false := by
  cases hv : reachableShore entries s t with
  | false => rfl
  | true => exact False.elim (h ((reachable_shore_true_iff entries s t).mp hv))

/-- A feasible flow with no augmenting path certifies the reachable cut's value. -/
theorem reachable_cut_value {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hc : Conserved entries s t) (hno : ¬ ResidualReach entries s t) :
    divergence entries s =
      (directedCutCapacity (network entries) (reachableShore entries s) : Int) := by
  exact (residual_closed_cut_minimum entries s t hc _
    (reachable_shore_source entries s) (unreachable_sink_outside entries s t hno)
    (reachable_shore_closed entries s)).1

theorem reachable_cut_minimum {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hc : Conserved entries s t) (hno : ¬ ResidualReach entries s t) :
    MinimumSourceCut (network entries) s t (reachableShore entries s) := by
  exact ⟨reachable_shore_source entries s, unreachable_sink_outside entries s t hno,
    (residual_closed_cut_minimum entries s t hc _
      (reachable_shore_source entries s) (unreachable_sink_outside entries s t hno)
      (reachable_shore_closed entries s)).2⟩

/-- The residual source shore is contained in every minimum source shore. -/
theorem reachable_cut_least_minimum {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hc : Conserved entries s t) (hno : ¬ ResidualReach entries s t) :
    LeastMinimumSourceCut (network entries) s t (reachableShore entries s) := by
  have hmin := reachable_cut_minimum entries s t hc hno
  have hval := reachable_cut_value entries s t hc hno
  refine ⟨hmin, ?_⟩
  intro W hw v hv
  have hle := hmin.2.2 W hw.1 hw.2.1
  have hge := hw.2.2 _ hmin.1 hmin.2.1
  have hcap : directedCutCapacity (network entries) W =
      directedCutCapacity (network entries) (reachableShore entries s) := by omega
  have hnet := source_value_eq_cut_net entries s t hc W hw.1 hw.2.1
  have htight : cutNetFlow entries W = (directedCutCapacity (network entries) W : Int) := by
    rw [← hnet, hval, hcap]
  exact residual_reach_inside entries s W hw.1
    (tight_cut_residual_closed entries W htight) v
    ((reachable_shore_true_iff entries s v).mp hv)

/-- The zero-flow initialization retains every input arc record. -/
def zeroFlow (arcs : List (Arc V)) : List (Entry V) :=
  arcs.map fun a => ⟨a, 0, Nat.zero_le _⟩

@[simp] theorem zero_flow_network (arcs : List (Arc V)) : network (zeroFlow arcs) = arcs := by
  simp [network, zeroFlow, List.map_map, Function.comp_def]

@[simp] theorem zero_flow_divergence [DecidableEq V] (arcs : List (Arc V)) (v : V) :
    divergence (zeroFlow arcs) v = 0 := by
  induction arcs with
  | nil => rfl
  | cons a arcs ih => simp [zeroFlow, divergence, entryDivergence] at *; exact ih

theorem zero_flow_conserved [DecidableEq V] (arcs : List (Arc V)) (s t : V) :
    Conserved (zeroFlow arcs) s t := by
  intro v _ _
  exact zero_flow_divergence arcs v

theorem empty_residual_reach_iff (s v : V) :
    ResidualReach ([] : List (Entry V)) s v ↔ v = s := by
  constructor
  · intro hr
    induction hr with
    | source => rfl
    | next _ hstep _ => obtain ⟨e, he, _⟩ := hstep; simp at he
  · intro h; subst v; exact .source

/-- Empty networks return exactly the singleton source shore semantically. -/
theorem empty_reachable_shore [DecidableEq V] (s : V) :
    reachableShore ([] : List (Entry V)) s = fun v => decide (v = s) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [reachable_shore_true_iff, empty_residual_reach_iff]

end Flow
end Paper2
