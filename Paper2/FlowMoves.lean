import Paper2.FlowAugmentation

/-!
Executable finite residual moves retain original arc indices and orientations.
This is the representation used to connect shortest-path search to actual
capacity-checked per-record augmentation.
-/

namespace Paper2
namespace Flow

structure Move (entries : List (Entry V)) where
  index : Fin entries.length
  backward : Bool
  deriving DecidableEq

namespace Move

def entry {entries : List (Entry V)} (m : Move entries) : Entry V := entries.get m.index

def tail {entries : List (Entry V)} (m : Move entries) : V := moveTail m.entry m.backward

def head {entries : List (Entry V)} (m : Move entries) : V := moveHead m.entry m.backward

def residualCapacity {entries : List (Entry V)} (m : Move entries) : Nat :=
  if m.backward then m.entry.amount else m.entry.arc.capacity - m.entry.amount

def Valid {entries : List (Entry V)} (m : Move entries) : Prop := 0 < m.residualCapacity

instance {entries : List (Entry V)} (m : Move entries) : Decidable m.Valid := by
  unfold Valid
  infer_instance

end Move

def allMoves (entries : List (Entry V)) : List (Move entries) :=
  (List.finRange entries.length).flatMap fun i => [⟨i, false⟩, ⟨i, true⟩]

theorem mem_all_moves (entries : List (Entry V)) (m : Move entries) : m ∈ allMoves entries := by
  cases m with
  | mk i backward =>
    apply List.mem_flatMap.mpr
    refine ⟨i, by simp, ?_⟩
    cases backward <;> simp

theorem all_moves_length (entries : List (Entry V)) :
    (allMoves entries).length = 2 * entries.length := by
  have hl (xs : List (Fin entries.length)) :
      (xs.flatMap (fun i => ([⟨i, false⟩, ⟨i, true⟩] : List (Move entries)))).length =
        2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp at *; omega
  simpa [allMoves] using hl (List.finRange entries.length)

theorem move_entry_mem {entries : List (Entry V)} (m : Move entries) : m.entry ∈ entries := by
  exact List.getElem_mem m.index.isLt

theorem move_entry_get {entries : List (Entry V)} (m : Move entries) :
    entries[m.index.val]? = some m.entry := by
  exact List.getElem?_eq_some_iff.mpr ⟨m.index.isLt, rfl⟩

theorem valid_move_residual_step {entries : List (Entry V)} (m : Move entries)
    (hm : m.Valid) : ResidualStep entries m.tail m.head := by
  refine ⟨m.entry, move_entry_mem m, ?_⟩
  cases hb : m.backward with
  | false =>
    apply Or.inl
    refine ⟨by simp [Move.tail, moveTail, hb], by simp [Move.head, moveHead, hb], ?_⟩
    unfold Move.Valid Move.residualCapacity at hm
    simp only [hb, Bool.false_eq_true, ite_false] at hm
    omega
  | true =>
    apply Or.inr
    refine ⟨by simp [Move.tail, moveTail, hb], by simp [Move.head, moveHead, hb], ?_⟩
    simpa [Move.Valid, Move.residualCapacity, hb] using hm

/-- Every positive residual step is realized by an original-record move. -/
theorem residual_step_has_move (entries : List (Entry V)) (u v : V)
    (h : ResidualStep entries u v) :
    ∃ m : Move entries, m.Valid ∧ m.tail = u ∧ m.head = v := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he
  rcases h with h | h
  · let m : Move entries := ⟨⟨i, hi⟩, false⟩
    refine ⟨m, ?_, ?_, ?_⟩
    · simp only [Move.Valid, Move.residualCapacity, m, Bool.false_eq_true, ite_false]
      change 0 < (entries[i]).arc.capacity - (entries[i]).amount
      rw [hie]
      omega
    · simpa [Move.tail, moveTail, m, Move.entry, hie] using h.1
    · simpa [Move.head, moveHead, m, Move.entry, hie] using h.2.1
  · let m : Move entries := ⟨⟨i, hi⟩, true⟩
    refine ⟨m, ?_, ?_, ?_⟩
    · simpa [Move.Valid, Move.residualCapacity, m, Move.entry, hie] using h.2.2
    · simpa [Move.tail, moveTail, m, Move.entry, hie] using h.1
    · simpa [Move.head, moveHead, m, Move.entry, hie] using h.2.1

theorem push_entry_exists (e : Entry V) (backward : Bool) (delta : Nat)
    (h : delta ≤ if backward then e.amount else e.arc.capacity - e.amount) :
    ∃ e', pushEntry e backward delta = some e' := by
  cases backward with
  | false =>
    have hb := e.bounded
    have hc : e.amount + delta ≤ e.arc.capacity := by simp at h; omega
    exact ⟨⟨e.arc, e.amount + delta, hc⟩, by simp [pushEntry, hc]⟩
  | true =>
    have hc : delta ≤ e.amount := by simpa using h
    exact ⟨⟨e.arc, e.amount - delta, by have hb := e.bounded; omega⟩,
      by simp [pushEntry, hc]⟩

theorem augment_at_exists_of_entry (entries : List (Entry V)) (i : Nat)
    (e e' : Entry V) (backward : Bool) (delta : Nat)
    (he : entries[i]? = some e) (hp : pushEntry e backward delta = some e') :
    ∃ result, augmentAt entries i backward delta = some result := by
  induction entries generalizing i with
  | nil => simp at he
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst a
      exact ⟨e' :: as, by simp [augmentAt, hp]⟩
    | succ i =>
      obtain ⟨result, hr⟩ := ih i he
      exact ⟨a :: result, by simp [augmentAt, hr]⟩

/-- Any amount within the chosen residual capacity has an accepted actual update. -/
theorem move_augmentation_exists {entries : List (Entry V)} (m : Move entries)
    (delta : Nat) (hd : delta ≤ m.residualCapacity) :
    ∃ result, augmentAt entries m.index.val m.backward delta = some result := by
  obtain ⟨e', hp⟩ := push_entry_exists m.entry m.backward delta hd
  exact augment_at_exists_of_entry entries m.index.val m.entry e' m.backward delta
    (move_entry_get m) hp

end Flow
end Paper2
