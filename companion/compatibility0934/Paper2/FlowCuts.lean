import Paper2.FlowNetwork

/-!
Per-record feasible flows and exact residual-cut optimality. Parallel arcs have
independent flow entries. The source-shore certificate is derived from actual
vertex conservation and residual arcs, not assumed as a cut-value equality.
This module does not yet implement an augmenting-path loop or its cost bound.
-/

namespace Paper2
namespace Flow

structure Entry (V : Type) where
  arc : Arc V
  amount : Nat
  bounded : amount ≤ arc.capacity

/-- Forget only the per-record flow amount, retaining the ordered capacity arcs. -/
def network (entries : List (Entry V)) : List (Arc V) := entries.map Entry.arc

def entryDivergence [DecidableEq V] (entry : Entry V) (v : V) : Int :=
  (if entry.arc.tail = v then (entry.amount : Int) else 0) -
    (if entry.arc.head = v then (entry.amount : Int) else 0)

def divergence [DecidableEq V] (entries : List (Entry V)) (v : V) : Int :=
  (entries.map (fun e => entryDivergence e v)).sum

def Conserved [DecidableEq V] (entries : List (Entry V)) (s t : V) : Prop :=
  ∀ v, v ≠ s → v ≠ t → divergence entries v = 0

def netAcross (entry : Entry V) (U : V → Bool) : Int :=
  (if U entry.arc.tail then (entry.amount : Int) else 0) -
    (if U entry.arc.head then (entry.amount : Int) else 0)

def cutNetFlow (entries : List (Entry V)) (U : V → Bool) : Int :=
  (entries.map (fun e => netAcross e U)).sum

/-- Positive residual steps retain the identity of the underlying flow record.
Both orientations can be present and parallel records remain independent. -/
def ResidualStep (entries : List (Entry V)) (u v : V) : Prop :=
  ∃ e ∈ entries,
    (e.arc.tail = u ∧ e.arc.head = v ∧ e.amount < e.arc.capacity) ∨
    (e.arc.head = u ∧ e.arc.tail = v ∧ 0 < e.amount)

inductive ResidualReach (entries : List (Entry V)) (s : V) : V → Prop
  | source : ResidualReach entries s s
  | next {u v : V} : ResidualReach entries s u → ResidualStep entries u v →
      ResidualReach entries s v

def ResidualClosed (entries : List (Entry V)) (U : V → Bool) : Prop :=
  ∀ u v, U u = true → ResidualStep entries u v → U v = true

private theorem sum_map_add_int {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_sub_int {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x - g x)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_indicator {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (a : α) (q : Int) :
    (xs.map (fun w => if a = w then q else 0)).sum = if a ∈ xs then q else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hnd
    by_cases hax : a = x
    · subst a; simp [ih hn.2, hn.1]
    · simp [hax, ih hn.2]

private theorem sum_entry_divergence {n : Nat}
    (entry : Entry (Fin n)) (U : Fin n → Bool) :
    (((List.finRange n).filter U).map (entryDivergence entry)).sum = netAcross entry U := by
  have hnd : ((List.finRange n).filter U).Nodup :=
    List.Pairwise.filter U (List.nodup_finRange n)
  unfold entryDivergence
  rw [sum_map_sub_int, sum_indicator _ hnd, sum_indicator _ hnd]
  simp [netAcross]

/-- The divergence sum over a shore is the actual outgoing-minus-incoming flow. -/
theorem divergence_sum_eq_cut_net {n : Nat} (entries : List (Entry (Fin n)))
    (U : Fin n → Bool) :
    (((List.finRange n).filter U).map (divergence entries)).sum = cutNetFlow entries U := by
  induction entries with
  | nil =>
    have hn : divergence ([] : List (Entry (Fin n))) = (fun _ => 0) := by
      funext v; rfl
    rw [hn]
    have hz (xs : List (Fin n)) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    exact hz _
  | cons e es ih =>
    have hd (v : Fin n) : divergence (e :: es) v =
        entryDivergence e v + divergence es v := by simp [divergence]
    rw [funext hd, sum_map_add_int, sum_entry_divergence, ih]
    rfl

/-- Conservation reduces the shore divergence to the source value. -/
theorem source_value_eq_cut_net {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hc : Conserved entries s t) (U : Fin n → Bool)
    (hs : U s = true) (ht : U t = false) :
    divergence entries s = cutNetFlow entries U := by
  rw [← divergence_sum_eq_cut_net]
  have hnd : ((List.finRange n).filter U).Nodup :=
    List.Pairwise.filter U (List.nodup_finRange n)
  have hm : ((List.finRange n).filter U).map (divergence entries) =
      ((List.finRange n).filter U).map (fun v => if s = v then divergence entries s else 0) := by
    apply List.map_congr_left
    intro v hv
    have hu : U v = true := (List.mem_filter.mp hv).2
    by_cases hsv : s = v
    · simp [hsv]
    · have hvt : v ≠ t := by intro h; subst v; simp [ht] at hu
      simp [hsv, hc v (Ne.symm hsv) hvt]
  rw [hm, sum_indicator _ hnd]
  simp [hs]

/-- Every per-record signed crossing contribution is at most its cut capacity. -/
theorem net_across_le_capacity (entry : Entry V) (U : V → Bool) :
    netAcross entry U ≤ (arcCutCapacity U entry.arc : Int) := by
  have hb := entry.bounded
  cases ht : U entry.arc.tail <;> cases hh : U entry.arc.head <;>
    simp [netAcross, arcCutCapacity, directedCrosses, ht, hh] <;> omega

theorem cut_net_le_capacity (entries : List (Entry V)) (U : V → Bool) :
    cutNetFlow entries U ≤ (directedCutCapacity (network entries) U : Int) := by
  induction entries with
  | nil => simp [cutNetFlow, network, directedCutCapacity]
  | cons e es ih =>
    have he := net_across_le_capacity e U
    simp only [cutNetFlow, List.map_cons, List.sum_cons, network, directed_cut_cons,
      Int.natCast_add] at *
    omega

/-- Weak flow/cut duality, derived from per-vertex conservation. -/
theorem flow_value_le_cut {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hc : Conserved entries s t) (U : Fin n → Bool)
    (hs : U s = true) (ht : U t = false) :
    divergence entries s ≤ (directedCutCapacity (network entries) U : Int) := by
  rw [source_value_eq_cut_net entries s t hc U hs ht]
  exact cut_net_le_capacity entries U

/-- A residual-closed shore saturates every outward arc and carries no inward flow. -/
theorem closed_shore_arc_conditions (entries : List (Entry V)) (U : V → Bool)
    (hc : ResidualClosed entries U) (e : Entry V) (he : e ∈ entries) :
    (U e.arc.tail = true → U e.arc.head = false → e.amount = e.arc.capacity) ∧
    (U e.arc.head = true → U e.arc.tail = false → e.amount = 0) := by
  constructor
  · intro ht hh
    have hb := e.bounded
    by_cases heq : e.amount = e.arc.capacity
    · exact heq
    have hlt : e.amount < e.arc.capacity := by omega
    have hp : ResidualStep entries e.arc.tail e.arc.head :=
      ⟨e, he, Or.inl ⟨rfl, rfl, hlt⟩⟩
    have := hc _ _ ht hp
    simp [hh] at this
  · intro hh ht
    by_cases heq : e.amount = 0
    · exact heq
    have hp : ResidualStep entries e.arc.head e.arc.tail :=
      ⟨e, he, Or.inr ⟨rfl, rfl, by omega⟩⟩
    have := hc _ _ hh hp
    simp [ht] at this

theorem closed_cut_net_eq_capacity (entries : List (Entry V)) (U : V → Bool)
    (hc : ResidualClosed entries U) :
    cutNetFlow entries U = (directedCutCapacity (network entries) U : Int) := by
  have he (e : Entry V) (hm : e ∈ entries) :
      netAcross e U = (arcCutCapacity U e.arc : Int) := by
    have h := closed_shore_arc_conditions entries U hc e hm
    cases ht : U e.arc.tail <;> cases hh : U e.arc.head
    · simp [netAcross, arcCutCapacity, directedCrosses, ht, hh]
    · simp [netAcross, arcCutCapacity, directedCrosses, ht, hh, h.2 hh ht]
    · simp [netAcross, arcCutCapacity, directedCrosses, ht, hh, h.1 ht hh]
    · simp [netAcross, arcCutCapacity, directedCrosses, ht, hh]
  have hsum (xs : List (Entry V)) (hx : ∀ e ∈ xs, e ∈ entries) :
      cutNetFlow xs U = (directedCutCapacity (network xs) U : Int) := by
    induction xs with
    | nil => simp [cutNetFlow, network, directedCutCapacity]
    | cons e es ih =>
      have hh := he e (hx e (by simp))
      have ht := ih (fun a ha => hx a (by simp [ha]))
      simp only [cutNetFlow, List.map_cons, List.sum_cons, network, directed_cut_cons,
        Int.natCast_add] at *
      omega
  exact hsum entries (fun _ h => h)

/-- A source-containing sink-avoiding residual-closed shore is minimum. -/
theorem residual_closed_cut_minimum {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hcon : Conserved entries s t) (U : Fin n → Bool)
    (hs : U s = true) (ht : U t = false) (hcl : ResidualClosed entries U) :
    divergence entries s = (directedCutCapacity (network entries) U : Int) ∧
    ∀ W : Fin n → Bool, W s = true → W t = false →
      directedCutCapacity (network entries) U ≤ directedCutCapacity (network entries) W := by
  have hv := source_value_eq_cut_net entries s t hcon U hs ht
  rw [closed_cut_net_eq_capacity entries U hcl] at hv
  refine ⟨hv, ?_⟩
  intro W hws hwt
  have hw := flow_value_le_cut entries s t hcon W hws hwt
  omega

end Flow
end Paper2
