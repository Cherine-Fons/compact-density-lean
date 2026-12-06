import Paper2.ResidualSearch

/-!
Executable per-record augmentation and path-trace conservation. An accepted
update modifies one indexed original arc, preserving its capacity and endpoints.
The trace theorem composes these actual updates and derives source/sink change
by telescoping incidence. Constructing a simple shortest residual path and the
Edmonds--Karp loop/count are still separate obligations.
-/

namespace Paper2
namespace Flow

def moveTail (e : Entry V) (backward : Bool) : V :=
  if backward then e.arc.head else e.arc.tail

def moveHead (e : Entry V) (backward : Bool) : V :=
  if backward then e.arc.tail else e.arc.head

def nodeIncrement [DecidableEq V] (u v w : V) (delta : Nat) : Int :=
  (if u = w then (delta : Int) else 0) - (if v = w then (delta : Int) else 0)

def pushEntry (e : Entry V) (backward : Bool) (delta : Nat) : Option (Entry V) :=
  if backward then
    if h : delta ≤ e.amount then
      some ⟨e.arc, e.amount - delta, by have hb := e.bounded; omega⟩
    else none
  else
    if h : e.amount + delta ≤ e.arc.capacity then
      some ⟨e.arc, e.amount + delta, h⟩
    else none

/-- Indexing is by record position, so equal parallel arcs can be updated independently. -/
def augmentAt : List (Entry V) → Nat → Bool → Nat → Option (List (Entry V))
  | [], _, _, _ => none
  | e :: es, 0, backward, delta => (pushEntry e backward delta).map (fun e' => e' :: es)
  | e :: es, i + 1, backward, delta =>
      (augmentAt es i backward delta).map (fun es' => e :: es')

theorem push_entry_network (e e' : Entry V) (backward : Bool) (delta : Nat)
    (h : pushEntry e backward delta = some e') : e'.arc = e.arc := by
  cases backward <;> simp only [pushEntry, Bool.false_eq_true, ite_false, ite_true] at h
  · split at h
    · cases h; rfl
    · contradiction
  · split at h
    · cases h; rfl
    · contradiction

theorem push_entry_divergence [DecidableEq V] (e e' : Entry V) (backward : Bool)
    (delta : Nat) (h : pushEntry e backward delta = some e') (w : V) :
    entryDivergence e' w = entryDivergence e w +
      nodeIncrement (moveTail e backward) (moveHead e backward) w delta := by
  cases backward <;> simp only [pushEntry, Bool.false_eq_true, ite_false, ite_true] at h
  · split at h
    · cases h
      by_cases ht : e.arc.tail = w <;> by_cases hh : e.arc.head = w <;>
        simp [entryDivergence, nodeIncrement, moveTail, moveHead, ht, hh] <;> omega
    · contradiction
  · split at h
    · cases h
      by_cases ht : e.arc.tail = w <;> by_cases hh : e.arc.head = w <;>
        simp [entryDivergence, nodeIncrement, moveTail, moveHead, ht, hh] <;> omega
    · contradiction

/-- Every successful indexed update preserves the exact original ordered network. -/
theorem augment_at_network (entries result : List (Entry V)) (i : Nat)
    (backward : Bool) (delta : Nat) (h : augmentAt entries i backward delta = some result) :
    network result = network entries := by
  induction entries generalizing i result with
  | nil => simp [augmentAt] at h
  | cons e es ih =>
    cases i with
    | zero =>
      simp only [augmentAt] at h
      cases hp : pushEntry e backward delta with
      | none => simp [hp] at h
      | some e' =>
        simp only [hp, Option.map_some, Option.some.injEq] at h
        subst result
        simp [network, push_entry_network e e' backward delta hp]
    | succ i =>
      simp only [augmentAt] at h
      cases hr : augmentAt es i backward delta with
      | none => simp [hr] at h
      | some es' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst result
        have ht := ih es' i hr
        simp only [network, List.map_cons] at *
        rw [ht]

/-- The exact incidence change of an accepted indexed update. -/
theorem augment_at_divergence [DecidableEq V] (entries result : List (Entry V))
    (i : Nat) (backward : Bool) (delta : Nat)
    (h : augmentAt entries i backward delta = some result) :
    ∃ e, entries[i]? = some e ∧ ∀ w,
      divergence result w = divergence entries w +
        nodeIncrement (moveTail e backward) (moveHead e backward) w delta := by
  induction entries generalizing i result with
  | nil => simp [augmentAt] at h
  | cons e es ih =>
    cases i with
    | zero =>
      simp only [augmentAt] at h
      cases hp : pushEntry e backward delta with
      | none => simp [hp] at h
      | some e' =>
        simp only [hp, Option.map_some, Option.some.injEq] at h
        subst result
        refine ⟨e, rfl, ?_⟩
        intro w
        have hd := push_entry_divergence e e' backward delta hp w
        simp only [divergence, List.map_cons, List.sum_cons] at *
        omega
    | succ i =>
      simp only [augmentAt] at h
      cases hr : augmentAt es i backward delta with
      | none => simp [hr] at h
      | some es' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst result
        obtain ⟨a, ha, hd⟩ := ih es' i hr
        refine ⟨a, ha, ?_⟩
        intro w
        have hw := hd w
        simp only [divergence, List.map_cons, List.sum_cons] at *
        omega

/-- A trace records actual accepted indexed updates along consecutive vertices.
It has no assumed conservation or objective-change field. -/
inductive AugmentTrace (delta : Nat) : List (Entry V) → V → List (Entry V) → V → Prop
  | refl (entries : List (Entry V)) (v : V) : AugmentTrace delta entries v entries v
  | step {entries middle result : List (Entry V)} {u v w : V}
      (i : Nat) (backward : Bool) (e : Entry V)
      (he : entries[i]? = some e)
      (ht : moveTail e backward = u) (hh : moveHead e backward = v)
      (hp : augmentAt entries i backward delta = some middle)
      (rest : AugmentTrace delta middle v result w) :
      AugmentTrace delta entries u result w

theorem augment_trace_network (delta : Nat) (entries result : List (Entry V)) (u v : V)
    (h : AugmentTrace delta entries u result v) : network result = network entries := by
  induction h with
  | refl => rfl
  | step i backward _ _ _ _ hp _ ih =>
    exact ih.trans (augment_at_network _ _ i backward delta hp)

/-- Telescoping derives the complete path's net source/sink change. -/
theorem augment_trace_divergence [DecidableEq V] (delta : Nat)
    (entries result : List (Entry V)) (u v : V)
    (h : AugmentTrace delta entries u result v) (w : V) :
    divergence result w = divergence entries w + nodeIncrement u v w delta := by
  induction h with
  | refl => simp [nodeIncrement]
  | step i backward e he ht hh hp _ ih =>
    obtain ⟨a, ha, hd⟩ := augment_at_divergence _ _ i backward delta hp
    have hae : a = e := by rw [he] at ha; exact Option.some.inj ha.symm
    subst a
    have hstep := hd w
    rw [ht, hh] at hstep
    unfold nodeIncrement at *
    omega

/-- Completing a source-to-sink augmentation preserves every internal conservation equation. -/
theorem augment_trace_conserved [DecidableEq V] (delta : Nat)
    (entries result : List (Entry V)) (s t : V) (hc : Conserved entries s t)
    (h : AugmentTrace delta entries s result t) : Conserved result s t := by
  intro v hvs hvt
  have hv := augment_trace_divergence delta entries result s t h v
  rw [hc v hvs hvt] at hv
  simpa [nodeIncrement, Ne.symm hvs, Ne.symm hvt] using hv

theorem augment_trace_source_value [DecidableEq V] (delta : Nat)
    (entries result : List (Entry V)) (s t : V) (hst : s ≠ t)
    (h : AugmentTrace delta entries s result t) :
    divergence result s = divergence entries s + (delta : Int) := by
  have hv := augment_trace_divergence delta entries result s t h s
  simpa [nodeIncrement, Ne.symm hst] using hv

theorem augment_trace_strict_value [DecidableEq V] (delta : Nat) (hd : 0 < delta)
    (entries result : List (Entry V)) (s t : V) (hst : s ≠ t)
    (h : AugmentTrace delta entries s result t) : divergence entries s < divergence result s := by
  have hv := augment_trace_source_value delta entries result s t hst h
  omega

end Flow
end Paper2
