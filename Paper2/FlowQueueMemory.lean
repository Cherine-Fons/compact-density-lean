import Paper2.FlowQueueStorage

/-! Epoch-marked reusable RAM search cells. Marking a new source increments one
epoch and writes three source cells; no vertex array is cleared per search.
Predecessors retain only the original record index and orientation. -/

namespace Paper2
namespace Flow

structure RecordTag where
  index : Nat
  backward : Bool
  deriving DecidableEq

def Move.tag {entries : List (Entry V)} (m : Move entries) : RecordTag :=
  ⟨m.index.val, m.backward⟩

def decodeMove (entries : List (Entry V)) (tag : RecordTag) : Option (Move entries) :=
  if h : tag.index < entries.length then some ⟨⟨tag.index, h⟩, tag.backward⟩ else none


/-- Sized decoder: its executable test reads the cached E scalar, never traverses
the original list. The equality proof is erased from execution. -/
def decodeMoveSized (entries : List (Entry V)) (edgeCount : Nat)
    (hsize : entries.length = edgeCount) (tag : RecordTag) : Option (Move entries) :=
  if h : tag.index < edgeCount then
    some ⟨⟨tag.index, by rw [hsize]; exact h⟩, tag.backward⟩
  else none

@[simp] theorem decode_move_sized_eq (entries : List (Entry V)) (edgeCount : Nat)
    (hsize : entries.length = edgeCount) (tag : RecordTag) :
    decodeMoveSized entries edgeCount hsize tag = decodeMove entries tag := by
  subst edgeCount
  rfl

@[simp] theorem decode_move_tag {entries : List (Entry V)} (m : Move entries) :
    decodeMove entries m.tag = some m := by
  cases m with
  | mk i b => simp [decodeMove, Move.tag, i.isLt]

structure EpochMemory (n : Nat) where
  epoch : Nat
  marks : Vector Nat n
  distances : Vector Nat n
  predecessors : Vector (Option RecordTag) n

def EpochMemory.initial (n : Nat) : EpochMemory n :=
  ⟨0, Vector.replicate n 0, Vector.replicate n 0, Vector.replicate n none⟩

def EpochMemory.seen (memory : EpochMemory n) (v : Fin n) : Bool :=
  decide (readCell memory.marks v = memory.epoch)

def EpochMemory.distance (memory : EpochMemory n) (v : Fin n) : Nat :=
  readCell memory.distances v

def EpochMemory.predecessor {n : Nat} (memory : EpochMemory n)
    (entries : List (Entry (Fin n))) (v : Fin n) : Option (Move entries) :=
  (readCell memory.predecessors v).bind (decodeMove entries)

def EpochMemory.result {n : Nat} (memory : EpochMemory n)
    (entries : List (Entry (Fin n))) : SearchResult entries :=
  ⟨memory.seen, memory.distance, memory.predecessor entries⟩


/-- Result closures capture the cached edge count for constant-time raw-tag
validation during subsequent predecessor extraction. -/
def EpochMemory.resultSized {n : Nat} (memory : EpochMemory n)
    (entries : List (Entry (Fin n))) (edgeCount : Nat) (hsize : entries.length = edgeCount) :
    SearchResult entries :=
  ⟨memory.seen, memory.distance, fun v =>
    (readCell memory.predecessors v).bind (decodeMoveSized entries edgeCount hsize)⟩

@[simp] theorem memory_result_sized_eq {n : Nat} (memory : EpochMemory n)
    (entries : List (Entry (Fin n))) (edgeCount : Nat) (hsize : entries.length = edgeCount) :
    memory.resultSized entries edgeCount hsize = memory.result entries := by
  subst edgeCount
  rfl

def EpochMemory.Bounded (memory : EpochMemory n) : Prop :=
  ∀ v, readCell memory.marks v ≤ memory.epoch

def EpochMemory.begin (memory : EpochMemory n) (s : Fin n) : EpochMemory n :=
  ⟨memory.epoch + 1, writeCell memory.marks s (memory.epoch+1),
    writeCell memory.distances s 0, writeCell memory.predecessors s none⟩

@[simp] theorem initial_memory_bounded (n : Nat) : (EpochMemory.initial n).Bounded := by
  intro v
  simp [EpochMemory.initial, readCell]

theorem begin_memory_bounded (memory : EpochMemory n) (s : Fin n)
    (hb : memory.Bounded) : (memory.begin s).Bounded := by
  intro v
  simp only [EpochMemory.begin, read_write]
  split
  · omega
  · have hv := hb v; omega

/-- The fresh epoch makes precisely the new source marked, regardless of old
searches or isolated vertices. -/
theorem begin_seen_iff (memory : EpochMemory n) (s v : Fin n)
    (hb : memory.Bounded) : (memory.begin s).seen v = true ↔ v = s := by
  simp only [EpochMemory.seen, EpochMemory.begin, read_write, decide_eq_true_eq]
  by_cases h : v = s
  · simp [h]
  · simp only [h, ite_false, iff_false]
    have hv := hb v
    omega

@[simp] theorem begin_source_distance (memory : EpochMemory n) (s : Fin n) :
    (memory.begin s).distance s = 0 := by simp [EpochMemory.distance, EpochMemory.begin]

/-- Three indexed writes discover one residual head at its parent's next level. -/
def EpochMemory.discover {n : Nat} (memory : EpochMemory n)
    {entries : List (Entry (Fin n))} (m : Move entries) : EpochMemory n :=
  ⟨memory.epoch, writeCell memory.marks m.head memory.epoch,
    writeCell memory.distances m.head (memory.distance m.tail + 1),
    writeCell memory.predecessors m.head (some m.tag)⟩

@[simp] theorem discover_seen_head {n : Nat} (memory : EpochMemory n)
    {entries : List (Entry (Fin n))} (m : Move entries) :
    (memory.discover m).seen m.head = true := by
  simp [EpochMemory.discover, EpochMemory.seen]

@[simp] theorem discover_distance_head {n : Nat} (memory : EpochMemory n)
    {entries : List (Entry (Fin n))} (m : Move entries) :
    (memory.discover m).distance m.head = memory.distance m.tail + 1 := by
  simp [EpochMemory.discover, EpochMemory.distance]

@[simp] theorem discover_predecessor_head {n : Nat} (memory : EpochMemory n)
    {entries : List (Entry (Fin n))} (m : Move entries) :
    (memory.discover m).predecessor entries m.head = some m := by
  simp [EpochMemory.discover, EpochMemory.predecessor]

theorem discover_seen_iff {n : Nat} (memory : EpochMemory n)
    {entries : List (Entry (Fin n))} (m : Move entries) (v : Fin n) :
    (memory.discover m).seen v = true ↔ v = m.head ∨ memory.seen v = true := by
  simp only [EpochMemory.discover, EpochMemory.seen, read_write, decide_eq_true_eq]
  by_cases h : v = m.head <;> simp [h]

/-- Discovery never changes the labels or predecessors of an already marked vertex. -/
theorem discover_old_cells {n : Nat} (memory : EpochMemory n)
    {entries : List (Entry (Fin n))} (m : Move entries)
    (hnew : memory.seen m.head = false) (v : Fin n) (hv : memory.seen v = true) :
    (memory.discover m).seen v = true ∧
    (memory.discover m).distance v = memory.distance v ∧
    (memory.discover m).predecessor entries v = memory.predecessor entries v := by
  have hne : v ≠ m.head := by intro h; subst v; rw [hnew] at hv; contradiction
  refine ⟨(discover_seen_iff memory m v).2 (Or.inr hv), ?_, ?_⟩
  · simp [EpochMemory.discover, EpochMemory.distance, read_write_other, hne]
  · simp [EpochMemory.discover, EpochMemory.predecessor, read_write_other, hne]

theorem discover_memory_bounded {n : Nat} (memory : EpochMemory n)
    {entries : List (Entry (Fin n))} (m : Move entries) (hb : memory.Bounded) :
    (memory.discover m).Bounded := by
  intro v
  simp only [EpochMemory.discover, read_write]
  split
  · omega
  · exact hb v

structure MemoryInvariant {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (memory : EpochMemory n) : Prop where
  bounded : memory.Bounded
  sourceSeen : memory.seen s = true
  sourceDistance : memory.distance s = 0
  parent : ∀ v, memory.seen v = true → v ≠ s →
    ∃ m, memory.predecessor entries v = some m ∧ m.Valid ∧ m.head = v ∧
      memory.seen m.tail = true ∧ memory.distance m.tail + 1 = memory.distance v

theorem begin_memory_invariant {n : Nat} (entries : List (Entry (Fin n)))
    (memory : EpochMemory n) (s : Fin n) (hb : memory.Bounded) :
    MemoryInvariant entries s (memory.begin s) := by
  refine ⟨begin_memory_bounded memory s hb, (begin_seen_iff memory s s hb).2 rfl,
    begin_source_distance memory s, ?_⟩
  intro v hv hvs
  exact False.elim (hvs ((begin_seen_iff memory s v hb).1 hv))

/-- Actual discovery preserves the whole predecessor-chain invariant. -/
theorem discover_memory_invariant {n : Nat} (entries : List (Entry (Fin n)))
    (memory : EpochMemory n) (s : Fin n) (m : Move entries)
    (h : MemoryInvariant entries s memory) (hvalid : m.Valid)
    (htail : memory.seen m.tail = true) (hnew : memory.seen m.head = false) :
    MemoryInvariant entries s (memory.discover m) := by
  have hs := discover_old_cells memory m hnew s h.sourceSeen
  refine ⟨discover_memory_bounded memory m h.bounded, hs.1,
    hs.2.1.trans h.sourceDistance, ?_⟩
  intro v hv hvs
  rcases (discover_seen_iff memory m v).1 hv with heq | hold
  · subst v
    have ht := discover_old_cells memory m hnew m.tail htail
    exact ⟨m, discover_predecessor_head memory m, hvalid, rfl, ht.1,
      by rw [ht.2.1, discover_distance_head]⟩
  · obtain ⟨a, hp, ha, hah, hat, had⟩ := h.parent v hold hvs
    have hvold := discover_old_cells memory m hnew v hold
    have htold := discover_old_cells memory m hnew a.tail hat
    refine ⟨a, hvold.2.2.trans hp, ha, hah, htold.1, ?_⟩
    rw [htold.2.1, hvold.2.1]
    exact had

end Flow
end Paper2
