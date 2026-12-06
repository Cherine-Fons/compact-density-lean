import Paper2.FlowSearchResult

/-!
A stateful executable search interface. The implementation must prove its own
correctness, epoch/cache invariants and preservation under changes of flow amounts.
These are explicit structure obligations, not axioms or assumed completed work.
The flow loop threads Memory so a concrete implementation can reuse vertex
records and topology instead of resetting O(N) cells before each search.
-/

namespace Paper2
namespace Flow

structure SearchMachine (n : Nat) where
  Memory : Type
  initial : List (Arc (Fin n)) → Memory
  good : List (Entry (Fin n)) → Memory → Prop
  run : (entries : List (Entry (Fin n))) → Fin n → Memory → SearchResult entries × Memory
  initial_good : ∀ arcs, good (zeroFlow arcs) (initial arcs)
  run_correct : ∀ entries s memory, good entries memory → SearchCorrect entries s (run entries s memory).1
  run_good : ∀ entries s memory, good entries memory → good entries (run entries s memory).2
  network_transport : ∀ entries result memory, network result = network entries →
    good entries memory → good result memory

end Flow
end Paper2
