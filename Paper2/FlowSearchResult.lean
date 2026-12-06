import Paper2.FlowMoves
import Paper2.FlowDistances

/-! Shared executable-search output interface. This file defines the data and
its specification; it does not assume a search oracle or prove that a particular
search routine meets this specification. -/

namespace Paper2
namespace Flow

structure SearchResult {n : Nat} (entries : List (Entry (Fin n))) where
  reached : Fin n → Bool
  distance : Fin n → Nat
  predecessor : Fin n → Option (Move entries)

/-- The specification to be proved by the concrete FIFO search implementation. -/
def SearchCorrect {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (r : SearchResult entries) : Prop :=
  (∀ v, r.reached v = true ↔ ResidualReach entries s v) ∧
  r.distance s = 0 ∧
  (∀ v, r.reached v = true → r.distance v = shortestDistance entries s v) ∧
  (∀ v, r.reached v = true → r.distance v ≤ n) ∧
  (∀ v, r.reached v = true → v ≠ s →
    ∃ m, r.predecessor v = some m ∧ m.Valid ∧ m.head = v ∧
      r.reached m.tail = true ∧ r.distance m.tail + 1 = r.distance v)

end Flow
end Paper2
