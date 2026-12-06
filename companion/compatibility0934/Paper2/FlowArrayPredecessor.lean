import Paper2.FlowPredecessor

/-!
Array-backed predecessor reconstruction. The semantic reference's `Move.tail`
reads a list; this implementation instead reads the one prebuilt record snapshot.
Its refinement proof permits reuse of the already checked path/correctness proof.
-/

namespace Paper2
namespace Flow

def arrayExtractBack {n : Nat} {entries : List (Entry (Fin n))}
    (records : Array (Entry (Fin n))) (r : SearchResult entries) (s : Fin n) :
    Nat → Fin n → List (Move entries) → Option (List (Move entries)) × Nat
  | fuel, v, suffix =>
    if v = s then (some suffix, 2) else
    match fuel with
    | 0 => (none, 3)
    | k+1 =>
      match r.predecessor v with
      | none => (none, 5)
      | some m =>
        match records[m.index.val]? with
        | none => (none, 7)
        | some e =>
          let rest := arrayExtractBack records r s k (moveTail e m.backward) (m :: suffix)
          (rest.1, 12 + rest.2)

theorem array_extract_back_refines {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s : Fin n) (fuel : Nat)
    (v : Fin n) (suffix : List (Move entries)) :
    (arrayExtractBack entries.toArray r s fuel v suffix).1 =
      (extractBack r s fuel v suffix).1 := by
  induction fuel generalizing v suffix with
  | zero => simp [arrayExtractBack, extractBack]
  | succ k ih =>
    by_cases hvs : v = s
    · simp [arrayExtractBack, extractBack, hvs]
    · cases hp : r.predecessor v with
      | none => simp [arrayExtractBack, extractBack, hvs, hp]
      | some m =>
        have hm := move_entry_get m
        simp only [arrayExtractBack, extractBack, hvs, ite_false, hp,
          List.getElem?_toArray, hm]
        exact ih m.tail (m :: suffix)

theorem array_extract_back_cost {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s : Fin n) (fuel : Nat)
    (v : Fin n) (suffix : List (Move entries)) :
    (arrayExtractBack entries.toArray r s fuel v suffix).2 ≤
      2 * (extractBack r s fuel v suffix).2 := by
  induction fuel generalizing v suffix with
  | zero =>
    by_cases hvs : v = s <;> simp [arrayExtractBack, extractBack, hvs]
  | succ k ih =>
    by_cases hvs : v = s
    · simp [arrayExtractBack, extractBack, hvs]
    · cases hp : r.predecessor v with
      | none => simp [arrayExtractBack, extractBack, hvs, hp]
      | some m =>
        have hm := move_entry_get m
        have hi := ih m.tail (m :: suffix)
        simp only [arrayExtractBack, extractBack, hvs, ite_false, hp,
          List.getElem?_toArray, hm]
        change 12 + (arrayExtractBack entries.toArray r s k m.tail (m :: suffix)).2 ≤ _
        omega

def fastPredecessorPath {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s t : Fin n) : Option (List (Move entries)) :=
  (arrayExtractBack entries.toArray r s n t []).1

@[simp] theorem fast_predecessor_path_eq {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s t : Fin n) :
    fastPredecessorPath r s t = predecessorPath r s t :=
  array_extract_back_refines r s n t []

theorem fast_predecessor_linear_cost {n : Nat} {entries : List (Entry (Fin n))}
    (r : SearchResult entries) (s t : Fin n) (hc : SearchCorrect entries s r)
    (hr : r.reached t = true) :
    (arrayExtractBack entries.toArray r s n t []).2 ≤ 20 * entries.length + 4 := by
  have ha := array_extract_back_cost r s n t []
  have hb := predecessor_path_linear_cost r s t hc hr
  omega

end Flow
end Paper2
