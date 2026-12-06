import Paper2.FlowQueueBFS
import Paper2.FlowSearchMachine

/-!
Persistent raw topology cache and epoch cells instantiate the executable search
machine. Changed flow amounts do not rebuild the N vertex buckets. A popped
bucket is decoded from fixed original-record tags; this costs only its length.
-/

namespace Paper2
namespace Flow

theorem decode_move_eq_some_iff {entries : List (Entry V)} (tag : RecordTag) (m : Move entries) :
    decodeMove entries tag = some m ↔ m.tag = tag := by
  cases tag with
  | mk i b =>
    cases m with
    | mk j c =>
      simp only [decodeMove, Move.tag]
      split
      · rename_i hi
        constructor
        · intro h
          cases h
          rfl
        · intro h
          cases h
          rfl
      · rename_i hi
        constructor
        · intro h; contradiction
        · intro h
          have hval := congrArg RecordTag.index h
          simp only at hval
          have hj := j.isLt
          omega

theorem network_equal_lengths (entries result : List (Entry V))
    (h : network result = network entries) : result.length = entries.length := by
  have hl := congrArg List.length h
  simpa [network] using hl

/-- Identical raw tags refer to identical fixed arcs across all accepted flow states. -/
theorem same_tag_same_arc (entries result : List (Entry V))
    (h : network result = network entries) (a : Move entries) (b : Move result)
    (htag : b.tag = a.tag) : b.entry.arc = a.entry.arc := by
  have hi : b.index.val = a.index.val := congrArg RecordTag.index htag
  have hn := congrArg (fun xs => xs[a.index.val]?) h
  have ha := move_entry_get a
  have hb := move_entry_get b
  rw [hi] at hb
  simpa [network, List.getElem?_map, ha, hb, Move.entry] using hn

theorem same_tag_same_tail (entries result : List (Entry V))
    (h : network result = network entries) (a : Move entries) (b : Move result)
    (htag : b.tag = a.tag) : b.tail = a.tail := by
  have ha := same_tag_same_arc entries result h a b htag
  have hb : b.backward = a.backward := congrArg RecordTag.backward htag
  simp [Move.tail, moveTail, hb, ha]

/-- Every tag can be transported to any equal-topology flow state. -/
theorem same_network_has_tag (entries result : List (Entry V))
    (h : network result = network entries) (a : Move entries) :
    ∃ b : Move result, b.tag = a.tag := by
  have hl := network_equal_lengths entries result h
  exact ⟨⟨⟨a.index.val, by rw [hl]; exact a.index.isLt⟩, a.backward⟩, rfl⟩

abbrev RawAdjacency (n : Nat) := Vector (List RecordTag) n

def rawAdjacency {n : Nat} (arcs : List (Arc (Fin n))) : RawAdjacency n :=
  (buildAdjacency (zeroFlow arcs)).map (fun ms => ms.map Move.tag)

/-- Decoding is lazy per popped vertex bucket; it does not traverse N cells. -/
def rawNeighbors {n : Nat} (entries : List (Entry (Fin n))) (table : RawAdjacency n)
    (v : Fin n) : List (Move entries) :=
  (readCell table v).filterMap (decodeMove entries)


/-- Actual per-bucket decoder captures one cached edge-count scalar. -/
def rawNeighborsSized {n : Nat} (entries : List (Entry (Fin n))) (edgeCount : Nat)
    (hsize : entries.length = edgeCount) (table : RawAdjacency n) (v : Fin n) : List (Move entries) :=
  (readCell table v).filterMap (decodeMoveSized entries edgeCount hsize)

@[simp] theorem raw_neighbors_sized_eq {n : Nat} (entries : List (Entry (Fin n))) (edgeCount : Nat)
    (hsize : entries.length = edgeCount) (table : RawAdjacency n) :
    rawNeighborsSized entries edgeCount hsize table = rawNeighbors entries table := by
  subst edgeCount
  rfl

theorem read_raw_adjacency {n : Nat} (arcs : List (Arc (Fin n))) (v : Fin n) :
    readCell (rawAdjacency arcs) v =
      (readCell (buildAdjacency (zeroFlow arcs)) v).map Move.tag := by
  simp [rawAdjacency, readCell]

/-- Persistent cached tags decode to exactly the current state's outgoing record
orientations, although their residual amounts may have changed. -/
theorem raw_neighbors_correct {n : Nat} (entries : List (Entry (Fin n)))
    (arcs : List (Arc (Fin n))) (hnet : network entries = arcs) :
    NeighborCorrect entries (rawNeighbors entries (rawAdjacency arcs)) := by
  intro m v
  have hzero : network entries = network (zeroFlow arcs) := by simpa using hnet
  simp only [rawNeighbors, read_raw_adjacency, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨tag, ⟨a, ha, hatag⟩, hdecode⟩
    subst tag
    have hm := (decode_move_eq_some_iff a.tag m).1 hdecode
    have ht := same_tag_same_tail (zeroFlow arcs) entries hzero a m hm
    exact ht.trans ((build_adjacency_exact (zeroFlow arcs) a v).1 ha)
  · intro htail
    obtain ⟨a, hatag⟩ := same_network_has_tag entries (zeroFlow arcs) hzero.symm m
    have ht := same_tag_same_tail entries (zeroFlow arcs) hzero.symm m a hatag
    have ha := (build_adjacency_exact (zeroFlow arcs) a v).2 (ht.trans htail)
    refine ⟨a.tag, ⟨a, ha, rfl⟩, ?_⟩
    exact (decode_move_eq_some_iff a.tag m).2 hatag.symm

structure QueueMachineMemory (n : Nat) where
  topology : List (Arc (Fin n))
  adjacency : RawAdjacency n
  cells : EpochMemory n

def QueueMachineMemory.initial {n : Nat} (arcs : List (Arc (Fin n))) : QueueMachineMemory n :=
  ⟨arcs, rawAdjacency arcs, EpochMemory.initial n⟩

def QueueMachineMemory.Good {n : Nat} (entries : List (Entry (Fin n)))
    (memory : QueueMachineMemory n) : Prop :=
  network entries = memory.topology ∧ memory.adjacency = rawAdjacency memory.topology ∧
    memory.cells.Bounded

def runQueueMachine {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (memory : QueueMachineMemory n) : SearchResult entries × QueueMachineMemory n :=
  let edgeCount := entries.length
  let neighbors := rawNeighborsSized entries edgeCount rfl memory.adjacency
  let pair := queueSearchByNeighbors entries s neighbors memory.cells
  (pair.1, { memory with cells := pair.2 })

theorem queue_machine_run_correct {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (memory : QueueMachineMemory n) (h : memory.Good entries) :
    SearchCorrect entries s (runQueueMachine entries s memory).1 ∧
      (runQueueMachine entries s memory).2.Good entries := by
  have htable : NeighborCorrect entries (rawNeighbors entries memory.adjacency) := by
    rw [h.2.1]
    exact raw_neighbors_correct entries memory.topology h.1
  have hc := queue_search_neighbors_correct entries s _ memory.cells htable h.2.2
  exact ⟨hc.1, h.1, h.2.1, hc.2⟩

/-- Concrete FIFO search implementation, including reusable epoch memory and
network-invariant cached topology, for the full executable flow solver. -/
def queueSearchMachine (n : Nat) : SearchMachine n where
  Memory := QueueMachineMemory n
  initial := QueueMachineMemory.initial
  good := QueueMachineMemory.Good
  run := runQueueMachine
  initial_good := by
    intro arcs
    exact ⟨zero_flow_network arcs, rfl, initial_memory_bounded n⟩
  run_correct := by
    intro entries s memory h
    exact (queue_machine_run_correct entries s memory h).1
  run_good := by
    intro entries s memory h
    exact (queue_machine_run_correct entries s memory h).2
  network_transport := by
    intro entries result memory hnet hgood
    exact ⟨hnet.trans hgood.1, hgood.2⟩

end Flow
end Paper2
