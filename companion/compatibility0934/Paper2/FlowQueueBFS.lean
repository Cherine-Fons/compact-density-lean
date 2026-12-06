import Paper2.FlowQueueMemory

/-!
Concrete FIFO residual search with indexed snapshots and reusable epoch cells.
The two queue stacks form consecutive distance levels. The invariant below
proves discovery, predecessor validity, closure, and exact shortest labels.
-/

namespace Paper2
namespace Flow

/-- RAM cell form of discovery, using endpoints already read from the snapshot. -/
def discoverCells (memory : EpochMemory n) (tail head : Fin n) (tag : RecordTag) : EpochMemory n :=
  ⟨memory.epoch, writeCell memory.marks head memory.epoch,
    writeCell memory.distances head (memory.distance tail + 1),
    writeCell memory.predecessors head (some tag)⟩

theorem discover_cells_snapshot {n : Nat} (memory : EpochMemory n)
    {entries : List (Entry (Fin n))} (m : Move entries) :
    discoverCells memory (snapshotTail (entrySnapshot entries) m)
      (snapshotHead (entrySnapshot entries) m) m.tag = memory.discover m := by
  simp [discoverCells, EpochMemory.discover]

structure QueueState (n : Nat) where
  memory : EpochMemory n
  queue : FIFO (Fin n)
  level : Nat
  done : List (Fin n)

def QueueState.covered (st : QueueState n) (held : List (Fin n)) : List (Fin n) :=
  st.done ++ held ++ st.queue.contents

def QueueState.discover {n : Nat} (st : QueueState n)
    {entries : List (Entry (Fin n))} (m : Move entries) : QueueState n :=
  { st with memory := st.memory.discover m, queue := st.queue.enqueue m.head }

/-- One real residual scan: indexed entry read, capacity test, epoch test, and
at most one discovery/enqueue. -/
def visitMove {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (m : Move entries)
    (st : QueueState n) : QueueState n :=
  let tail := snapshotTail records m
  let head := snapshotHead records m
  if 0 < snapshotCapacity records m ∧ st.memory.seen head = false then
    let nextMemory := discoverCells st.memory tail head m.tag
    { st with memory := nextMemory, queue := st.queue.enqueue head }
  else st

theorem visit_move_spec {n : Nat} {entries : List (Entry (Fin n))}
    (m : Move entries) (st : QueueState n) :
    visitMove (entrySnapshot entries) m st =
      if m.Valid ∧ st.memory.seen m.head = false then st.discover m else st := by
  simp only [visitMove, snapshot_tail_eq, snapshot_head_eq, snapshot_capacity_eq]
  rfl

def scanMoves {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) :
    List (Move entries) → QueueState n → QueueState n
  | [], st => st
  | m :: ms, st => scanMoves records ms (visitMove records m st)

structure QueueInvariant {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (held : List (Fin n)) (st : QueueState n) : Prop where
  memory : MemoryInvariant entries s st.memory
  cover : ∀ v, st.memory.seen v = true ↔ v ∈ st.covered held
  distinct : (st.covered held).Nodup
  frontLevel : ∀ v ∈ st.queue.front, st.memory.distance v = st.level
  backLevel : ∀ v ∈ st.queue.back, st.memory.distance v = st.level + 1
  heldLevel : ∀ v ∈ held, st.memory.distance v = st.level
  seenUpper : ∀ v, st.memory.seen v = true → st.memory.distance v ≤ st.level + 1
  closed : ∀ u ∈ st.done, ∀ v, ResidualStep entries u v →
    st.memory.seen v = true ∧ st.memory.distance v ≤ st.memory.distance u + 1

private theorem covered_front {n : Nat} (st : QueueState n) (held : List (Fin n))
    (v : Fin n) (hv : v ∈ st.queue.front) : v ∈ st.covered held := by
  simp [QueueState.covered, FIFO.contents, hv]

private theorem covered_back {n : Nat} (st : QueueState n) (held : List (Fin n))
    (v : Fin n) (hv : v ∈ st.queue.back) : v ∈ st.covered held := by
  simp [QueueState.covered, FIFO.contents, hv]

private theorem covered_done {n : Nat} (st : QueueState n) (held : List (Fin n))
    (v : Fin n) (hv : v ∈ st.done) : v ∈ st.covered held := by
  simp [QueueState.covered, hv]

private theorem covered_held {n : Nat} (st : QueueState n) (held : List (Fin n))
    (v : Fin n) (hv : v ∈ held) : v ∈ st.covered held := by
  simp [QueueState.covered, hv]

/-- The queue membership, no-duplicates, level, and predecessor invariants survive
an actual first discovery. -/
theorem queue_discovery_invariant {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (held : List (Fin n)) (st : QueueState n)
    (h : QueueInvariant entries s held st) (m : Move entries)
    (hvalid : m.Valid) (htail : st.memory.seen m.tail = true)
    (hlevel : st.memory.distance m.tail = st.level)
    (hnew : st.memory.seen m.head = false) :
    QueueInvariant entries s held (st.discover m) := by
  have hnot : m.head ∉ st.covered held := by
    intro hm
    have ht := (h.cover m.head).2 hm
    rw [hnew] at ht
    contradiction
  have hcov : (st.discover m).covered held = st.covered held ++ [m.head] := by
    simp [QueueState.discover, QueueState.covered, List.append_assoc]
  refine ⟨discover_memory_invariant entries st.memory s m h.memory hvalid htail hnew,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hcov]
    change (st.memory.discover m).seen v = true ↔ _
    rw [discover_seen_iff, h.cover]
    simp [or_comm]
  · rw [hcov]
    apply List.nodup_append.mpr
    refine ⟨h.distinct, by simp, ?_⟩
    intro a ha b hb heq
    simp only [List.mem_singleton] at hb
    subst b
    subst a
    exact hnot ha
  · intro v hv
    have hvold := (h.cover v).2 (covered_front st held v hv)
    have hx := discover_old_cells st.memory m hnew v hvold
    exact hx.2.1.trans (h.frontLevel v hv)
  · intro v hv
    change v ∈ m.head :: st.queue.back at hv
    rcases List.mem_cons.mp hv with heq | hv
    · subst v
      change (st.memory.discover m).distance m.head = st.level + 1
      rw [discover_distance_head, hlevel]
    · have hvold := (h.cover v).2 (covered_back st held v hv)
      have hx := discover_old_cells st.memory m hnew v hvold
      exact hx.2.1.trans (h.backLevel v hv)
  · intro v hv
    have hvold := (h.cover v).2 (covered_held st held v hv)
    have hx := discover_old_cells st.memory m hnew v hvold
    exact hx.2.1.trans (h.heldLevel v hv)
  · intro v hv
    rcases (discover_seen_iff st.memory m v).1 hv with heq | hv
    · subst v
      change (st.memory.discover m).distance m.head ≤ st.level + 1
      rw [discover_distance_head, hlevel]
      exact Nat.le_refl _
    · have hx := discover_old_cells st.memory m hnew v hv
      change (st.memory.discover m).distance v ≤ st.level + 1
      rw [hx.2.1]
      exact h.seenUpper v hv
  · intro u hu v hstep
    have huold := (h.cover u).2 (covered_done st held u hu)
    obtain ⟨hvold, hbound⟩ := h.closed u hu v hstep
    have hu' := discover_old_cells st.memory m hnew u huold
    have hv' := discover_old_cells st.memory m hnew v hvold
    exact ⟨hv'.1, by change (st.memory.discover m).distance v ≤
      (st.memory.discover m).distance u + 1; rw [hv'.2.1, hu'.2.1]; exact hbound⟩


/-- RAM scans preserve all previously discovered cells. -/
theorem visit_move_old_cells {n : Nat} {entries : List (Entry (Fin n))}
    (m : Move entries) (st : QueueState n) (v : Fin n) (hv : st.memory.seen v = true) :
    (visitMove (entrySnapshot entries) m st).memory.seen v = true ∧
    (visitMove (entrySnapshot entries) m st).memory.distance v = st.memory.distance v ∧
    (visitMove (entrySnapshot entries) m st).memory.predecessor entries v =
      st.memory.predecessor entries v := by
  rw [visit_move_spec]
  split
  · rename_i h
    exact discover_old_cells st.memory m h.2 v hv
  · exact ⟨hv, rfl, rfl⟩

theorem scan_moves_old_cells {n : Nat} {entries : List (Entry (Fin n))}
    (ms : List (Move entries)) (st : QueueState n) (v : Fin n) (hv : st.memory.seen v = true) :
    (scanMoves (entrySnapshot entries) ms st).memory.seen v = true ∧
    (scanMoves (entrySnapshot entries) ms st).memory.distance v = st.memory.distance v ∧
    (scanMoves (entrySnapshot entries) ms st).memory.predecessor entries v =
      st.memory.predecessor entries v := by
  induction ms generalizing st with
  | nil => exact ⟨hv, rfl, rfl⟩
  | cons m ms ih =>
    have hfirst := visit_move_old_cells m st v hv
    have hrest := ih (visitMove (entrySnapshot entries) m st) hfirst.1
    exact ⟨hrest.1, hrest.2.1.trans hfirst.2.1, hrest.2.2.trans hfirst.2.2⟩

theorem visit_move_shape {n : Nat} {entries : List (Entry (Fin n))}
    (m : Move entries) (st : QueueState n) :
    (visitMove (entrySnapshot entries) m st).done = st.done ∧
    (visitMove (entrySnapshot entries) m st).level = st.level := by
  rw [visit_move_spec]
  split <;> exact ⟨rfl, rfl⟩

theorem scan_moves_shape {n : Nat} {entries : List (Entry (Fin n))}
    (ms : List (Move entries)) (st : QueueState n) :
    (scanMoves (entrySnapshot entries) ms st).done = st.done ∧
    (scanMoves (entrySnapshot entries) ms st).level = st.level := by
  induction ms generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons m ms ih =>
    have hfirst := visit_move_shape m st
    have hrest := ih (visitMove (entrySnapshot entries) m st)
    exact ⟨hrest.1.trans hfirst.1, hrest.2.trans hfirst.2⟩

theorem visit_move_invariant {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (held : List (Fin n)) (st : QueueState n)
    (h : QueueInvariant entries s held st) (m : Move entries) (htail : m.tail ∈ held) :
    QueueInvariant entries s held (visitMove (entrySnapshot entries) m st) := by
  rw [visit_move_spec]
  split
  · rename_i hm
    exact queue_discovery_invariant entries s held st h m hm.1
      ((h.cover m.tail).2 (covered_held st held m.tail htail))
      (h.heldLevel m.tail htail) hm.2
  · exact h

/-- Scanning a valid move settles its head at a label at most parent+1. -/
theorem visit_move_settles {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (held : List (Fin n)) (st : QueueState n)
    (h : QueueInvariant entries s held st) (m : Move entries)
    (htail : m.tail ∈ held) (hvalid : m.Valid) :
    (visitMove (entrySnapshot entries) m st).memory.seen m.head = true ∧
    (visitMove (entrySnapshot entries) m st).memory.distance m.head ≤
      (visitMove (entrySnapshot entries) m st).memory.distance m.tail + 1 := by
  have htseen := (h.cover m.tail).2 (covered_held st held m.tail htail)
  have htlevel := h.heldLevel m.tail htail
  rw [visit_move_spec]
  by_cases hnew : st.memory.seen m.head = false
  · rw [ite_eq_left ⟨hvalid, hnew⟩]
    have hx := discover_old_cells st.memory m hnew m.tail htseen
    refine ⟨discover_seen_head st.memory m, ?_⟩
    change (st.memory.discover m).distance m.head ≤ (st.memory.discover m).distance m.tail + 1
    rw [discover_distance_head, hx.2.1]
    exact Nat.le_refl _
  · have hseen : st.memory.seen m.head = true := by
      cases hv : st.memory.seen m.head <;> simp_all
    simp only [hseen, Bool.true_eq_false, and_false, ite_false]
    exact ⟨True.intro, by rw [htlevel]; exact h.seenUpper m.head hseen⟩

/-- A whole adjacency scan preserves all invariants and settles every valid
outgoing indexed record encountered in that actual list. -/
theorem scan_moves_invariant_settled {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (held : List (Fin n)) (ms : List (Move entries)) (st : QueueState n)
    (h : QueueInvariant entries s held st) (htails : ∀ m ∈ ms, m.tail ∈ held) :
    QueueInvariant entries s held (scanMoves (entrySnapshot entries) ms st) ∧
    (∀ m ∈ ms, m.Valid →
      (scanMoves (entrySnapshot entries) ms st).memory.seen m.head = true ∧
      (scanMoves (entrySnapshot entries) ms st).memory.distance m.head ≤
        (scanMoves (entrySnapshot entries) ms st).memory.distance m.tail + 1) := by
  induction ms generalizing st with
  | nil => exact ⟨h, by simp⟩
  | cons m ms ih =>
    have hti := htails m (by simp)
    have hv := visit_move_invariant entries s held st h m hti
    obtain ⟨hr, hs⟩ := ih (visitMove (entrySnapshot entries) m st) hv
      (fun a ha => htails a (by simp [ha]))
    refine ⟨hr, ?_⟩
    intro a ha hav
    rcases List.mem_cons.mp ha with heq | ha
    · subst a
      have hsettled := visit_move_settles entries s held st h m hti hav
      have htseen := (hv.cover m.tail).2
        (covered_held (visitMove (entrySnapshot entries) m st) held m.tail hti)
      have hh := scan_moves_old_cells ms (visitMove (entrySnapshot entries) m st) m.head hsettled.1
      have ht := scan_moves_old_cells ms (visitMove (entrySnapshot entries) m st) m.tail htseen
      exact ⟨hh.1, by simp only [scanMoves]; rw [hh.2.1, ht.2.1]; exact hsettled.2⟩
    · exact hs a ha hav


/-- Pop one FIFO vertex, transferring the back stack only between consecutive
levels. The reversal is the same explicitly charged queue transfer as above. -/
def popQueue (st : QueueState n) : Option (Fin n × QueueState n) :=
  match st.queue.front with
  | u :: us => some (u, { st with queue := ⟨us, st.queue.back⟩ })
  | [] => match st.queue.back.reverse with
    | [] => none
    | u :: us => some (u, { st with queue := ⟨us, []⟩, level := st.level + 1 })

private theorem queue_pop_rearrange {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (st : QueueState n) (h : QueueInvariant entries s [] st)
    (u : Fin n) (q : FIFO (Fin n)) (level : Nat)
    (hc : st.queue.contents = u :: q.contents)
    (hf : ∀ v ∈ q.front, st.memory.distance v = level)
    (hb : ∀ v ∈ q.back, st.memory.distance v = level+1)
    (hu : st.memory.distance u = level)
    (hle : st.level ≤ level) :
    QueueInvariant entries s [u] { st with queue := q, level := level } := by
  have heq : ({ st with queue := q, level := level } : QueueState n).covered [u] =
      st.covered [] := by
    simp only [QueueState.covered, List.append_nil, hc]
    simp [List.append_assoc]
  refine ⟨h.memory, ?_, ?_, hf, hb, ?_, ?_, ?_⟩
  · intro v; rw [heq]; exact h.cover v
  · rw [heq]; exact h.distinct
  · intro v hv; simp only [List.mem_singleton] at hv; subst v; exact hu
  · intro v hv; have hx := h.seenUpper v hv; dsimp only; omega
  · exact h.closed

theorem pop_queue_invariant {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (st next : QueueState n) (u : Fin n)
    (h : QueueInvariant entries s [] st) (hp : popQueue st = some (u, next)) :
    QueueInvariant entries s [u] next ∧ next.memory = st.memory ∧ next.done = st.done := by
  cases hf : st.queue.front with
  | cons a as =>
    simp only [popQueue, hf, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    refine ⟨queue_pop_rearrange entries s st h a ⟨as, st.queue.back⟩ st.level ?_ ?_ ?_ ?_ (Nat.le_refl _), rfl, rfl⟩
    · simp [FIFO.contents, hf]
    · intro v hv; exact h.frontLevel v (by rw [hf]; simp [hv])
    · exact h.backLevel
    · exact h.frontLevel a (by rw [hf]; simp)
  | nil =>
    cases hr : st.queue.back.reverse with
    | nil => simp [popQueue, hf, hr] at hp
    | cons a as =>
      simp only [popQueue, hf, hr, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      refine ⟨queue_pop_rearrange entries s st h a ⟨as, []⟩ (st.level+1) ?_ ?_ ?_ ?_ (by omega), rfl, rfl⟩
      · simp [FIFO.contents, hf, hr]
      · intro v hv
        apply h.backLevel v
        have hm : v ∈ st.queue.back.reverse := by rw [hr]; simp [hv]
        simpa using hm
      · simp
      · apply h.backLevel a
        have hm : a ∈ st.queue.back.reverse := by rw [hr]; simp
        simpa using hm

theorem pop_queue_none_iff (st : QueueState n) : popQueue st = none ↔ st.queue.contents = [] := by
  cases hf : st.queue.front with
  | nil => cases hr : st.queue.back.reverse <;> simp [popQueue, FIFO.contents, hf, hr]
  | cons a as => simp [popQueue, FIFO.contents, hf]

/-- Finish a completely scanned vertex; the done stack is bookkeeping for the
verified scan count and grows by one constant-time cons. -/
def finishVertex (st : QueueState n) (u : Fin n) : QueueState n :=
  { st with done := u :: st.done }

theorem finish_vertex_invariant {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (st : QueueState n) (u : Fin n)
    (h : QueueInvariant entries s [u] st)
    (hclosed : ∀ v, ResidualStep entries u v →
      st.memory.seen v = true ∧ st.memory.distance v ≤ st.memory.distance u + 1) :
    QueueInvariant entries s [] (finishVertex st u) := by
  have hp : (st.covered [u]).Perm ((finishVertex st u).covered []) := by
    simp [QueueState.covered, finishVertex, List.append_assoc]
  refine ⟨h.memory, ?_, hp.nodup h.distinct, h.frontLevel, h.backLevel, by simp, h.seenUpper, ?_⟩
  · intro v
    change st.memory.seen v = true ↔ v ∈ (finishVertex st u).covered []
    rw [h.cover]
    exact hp.mem_iff
  · intro a ha v hstep
    change a ∈ u :: st.done at ha
    rcases List.mem_cons.mp ha with heq | ha
    · subst a; exact hclosed v hstep
    · exact h.closed a ha v hstep

def AdjacencyCorrect {n : Nat} (entries : List (Entry (Fin n))) (table : Adjacency entries) : Prop :=
  ∀ m v, m ∈ readCell table v ↔ m.tail = v

def NeighborCorrect {n : Nat} (entries : List (Entry (Fin n)))
    (table : Fin n → List (Move entries)) : Prop :=
  ∀ m v, m ∈ table v ↔ m.tail = v

def queueRound {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (table : Fin n → List (Move entries))
    (st : QueueState n) : Option (QueueState n) :=
  (popQueue st).map fun (u, held) =>
    finishVertex (scanMoves records (table u) held) u

/-- One complete FIFO round scans precisely the popped tail's cached adjacency. -/
theorem queue_round_invariant {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (table : Fin n → List (Move entries)) (htable : NeighborCorrect entries table)
    (st next : QueueState n) (h : QueueInvariant entries s [] st)
    (hr : queueRound (entrySnapshot entries) table st = some next) :
    QueueInvariant entries s [] next ∧ next.done.length = st.done.length + 1 := by
  cases hp : popQueue st with
  | none => simp [queueRound, hp] at hr
  | some pair =>
    obtain ⟨u, held⟩ := pair
    simp only [queueRound, hp, Option.map_some, Option.some.injEq] at hr
    subst next
    obtain ⟨hi, _, hd⟩ := pop_queue_invariant entries s st held u h hp
    obtain ⟨hscan, hsettled⟩ := scan_moves_invariant_settled entries s [u]
      (table u) held hi (by
        intro m hm
        simp only [List.mem_singleton]
        exact (htable m u).1 hm)
    refine ⟨finish_vertex_invariant entries s _ u hscan ?_, ?_⟩
    · intro v hstep
      obtain ⟨m, hm, hmt, hmh⟩ := residual_step_has_move entries u v hstep
      have hx := hsettled m ((htable m u).2 hmt) hm
      rw [hmt, hmh] at hx
      exact hx
    · have hs := (scan_moves_shape (table u) held).1
      simp only [finishVertex, List.length_cons]
      rw [hs, hd]

theorem queue_round_none_iff {n : Nat} (entries : List (Entry (Fin n)))
    (table : Fin n → List (Move entries)) (st : QueueState n) :
    queueRound (entrySnapshot entries) table st = none ↔ st.queue.contents = [] := by
  simp [queueRound, pop_queue_none_iff]

def queueLoop {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) (table : Fin n → List (Move entries)) :
    Nat → QueueState n → QueueState n
  | 0, st => st
  | fuel+1, st => match queueRound records table st with
    | none => st
    | some next => queueLoop records table fuel next

def beginQueue (memory : EpochMemory n) (s : Fin n) : QueueState n :=
  ⟨memory.begin s, ⟨[s], []⟩, 0, []⟩

theorem begin_queue_invariant {n : Nat} (entries : List (Entry (Fin n)))
    (memory : EpochMemory n) (s : Fin n) (hb : memory.Bounded) :
    QueueInvariant entries s [] (beginQueue memory s) := by
  refine ⟨begin_memory_invariant entries memory s hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simpa [beginQueue, QueueState.covered, FIFO.contents] using begin_seen_iff memory s v hb
  · simp [beginQueue, QueueState.covered, FIFO.contents]
  · intro v hv
    change v ∈ [s] at hv
    simp only [List.mem_singleton] at hv
    subst v
    exact begin_source_distance memory s
  · simp [beginQueue]
  · simp
  · intro v hv
    have heq := (begin_seen_iff memory s v hb).1 hv
    subst v
    change (memory.begin s).distance s ≤ 0+1
    rw [begin_source_distance]
    omega
  · simp [beginQueue]

/-- Unique discovered vertices bound done+queued by the finite vertex universe. -/
theorem queue_distinct_count {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (st : QueueState n) (h : QueueInvariant entries s [] st) :
    st.done.length + st.queue.contents.length ≤ n := by
  have hs : st.covered [] ⊆ List.finRange n := by intro v _; exact List.mem_finRange v
  have hl := h.distinct.length_le_of_subset hs
  simpa [QueueState.covered] using hl

/-- Fuel n is a proof bound only: the executable loop stops as soon as its FIFO
is empty. It performs one round per distinct reached vertex. -/
theorem queue_loop_complete {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (table : Fin n → List (Move entries)) (htable : NeighborCorrect entries table)
    (fuel : Nat) (st : QueueState n) (h : QueueInvariant entries s [] st)
    (hbudget : n ≤ st.done.length + fuel) :
    QueueInvariant entries s [] (queueLoop (entrySnapshot entries) table fuel st) ∧
      (queueLoop (entrySnapshot entries) table fuel st).queue.contents = [] := by
  induction fuel generalizing st with
  | zero =>
    have hc := queue_distinct_count entries s st h
    have hlen : st.queue.contents.length = 0 := by omega
    exact ⟨h, List.length_eq_zero_iff.mp hlen⟩
  | succ fuel ih =>
    cases hr : queueRound (entrySnapshot entries) table st with
    | none =>
      have hn := (queue_round_none_iff entries table st).1 hr
      simpa only [queueLoop, hr] using And.intro h hn
    | some next =>
      obtain ⟨hi, hl⟩ := queue_round_invariant entries s table htable st next h hr
      have hb : n ≤ next.done.length + fuel := by omega
      simpa only [queueLoop, hr] using ih next hi hb


/-- Strict predecessor levels yield an actual residual walk for every discovered
vertex; this uses no reachability oracle or assumed path. -/
theorem memory_invariant_walk {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (memory : EpochMemory n) (h : MemoryInvariant entries s memory)
    (v : Fin n) (hv : memory.seen v = true) :
    ResidualWalk entries s (memory.distance v) v := by
  generalize hk : memory.distance v = k
  induction k using Nat.strongRecOn generalizing v with
  | ind k ih =>
    by_cases hvs : v = s
    · subst v
      rw [h.sourceDistance] at hk
      subst k
      exact .zero
    · obtain ⟨m, _, hm, hhead, htail, hd⟩ := h.parent v hv hvs
      have hlt : memory.distance m.tail < k := by omega
      have hw := ih (memory.distance m.tail) hlt m.tail htail rfl
      have hs := valid_move_residual_step m hm
      rw [hhead] at hs
      have hk' : k = memory.distance m.tail + 1 := by omega
      rw [hk']
      exact .step hw hs

theorem finished_queue_seen_iff {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (st : QueueState n) (h : QueueInvariant entries s [] st)
    (hempty : st.queue.contents = []) (v : Fin n) :
    st.memory.seen v = true ↔ ResidualReach entries s v := by
  constructor
  · intro hv
    exact residual_walk_reachable entries s v _ (memory_invariant_walk entries s st.memory h.memory v hv)
  · intro hr
    induction hr with
    | source => exact h.memory.sourceSeen
    | @next u v _ hs ihu =>
      have hu := (h.cover u).1 ihu
      have hdone : u ∈ st.done := by simpa [QueueState.covered, hempty] using hu
      exact (h.closed u hdone v hs).1

theorem finished_queue_distance_le_walk {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (st : QueueState n) (h : QueueInvariant entries s [] st)
    (hempty : st.queue.contents = []) (v : Fin n) (k : Nat)
    (hw : ResidualWalk entries s k v) : st.memory.distance v ≤ k := by
  induction hw with
  | zero => rw [h.memory.sourceDistance]; exact Nat.le_refl _
  | @step k u v hwalk hs ih =>
    have hr := residual_walk_reachable entries s u k hwalk
    have hu := (finished_queue_seen_iff entries s st h hempty u).2 hr
    have hm := (h.cover u).1 hu
    have hdone : u ∈ st.done := by simpa [QueueState.covered, hempty] using hm
    have hd := (h.closed u hdone v hs).2
    omega

/-- FIFO closure plus predecessor soundness proves exact shortest labels and the
complete search specification, including arbitrary predecessor ties. -/
theorem finished_queue_search_correct {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (st : QueueState n) (h : QueueInvariant entries s [] st)
    (hempty : st.queue.contents = []) : SearchCorrect entries s (st.memory.result entries) := by
  have heq : ∀ v, st.memory.seen v = true → st.memory.distance v = shortestDistance entries s v := by
    intro v hv
    have hr := (finished_queue_seen_iff entries s st h hempty v).1 hv
    have hshort : ShortestResidualWalk entries s (st.memory.distance v) v :=
      ⟨memory_invariant_walk entries s st.memory h.memory v hv,
        fun k hk => finished_queue_distance_le_walk entries s st h hempty v k hk⟩
    exact shortest_walk_length_unique entries s v _ _ hshort
      (shortest_distance_reachable entries s v hr).2
  refine ⟨finished_queue_seen_iff entries s st h hempty, h.memory.sourceDistance, heq, ?_, h.memory.parent⟩
  intro v hv
  change st.memory.distance v ≤ n
  rw [heq v hv]
  exact (shortest_distance_reachable entries s v
    ((finished_queue_seen_iff entries s st h hempty v).1 hv)).1

/-- The reusable-memory cached FIFO search. Adjacency and epoch cells are supplied
once by the caller; only the E-entry snapshot is rebuilt for current amounts. -/
def queueSearchByNeighbors {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (table : Fin n → List (Move entries)) (memory : EpochMemory n) : SearchResult entries × EpochMemory n :=
  let edgeCount := entries.length
  let records := entrySnapshot entries
  let result := queueLoop records table n (beginQueue memory s)
  (result.memory.resultSized entries edgeCount rfl, result.memory)

/-- Complete unconditional correctness under the checked cache/memory invariants. -/
theorem queue_search_neighbors_correct {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (table : Fin n → List (Move entries)) (memory : EpochMemory n)
    (htable : NeighborCorrect entries table) (hmem : memory.Bounded) :
    SearchCorrect entries s (queueSearchByNeighbors entries s table memory).1 ∧
      (queueSearchByNeighbors entries s table memory).2.Bounded := by
  obtain ⟨hi, he⟩ := queue_loop_complete entries s table htable n (beginQueue memory s)
    (begin_queue_invariant entries memory s hmem) (by simp [beginQueue])
  exact ⟨finished_queue_search_correct entries s _ hi he, hi.memory.bounded⟩


/-- Vector-table wrapper retained for callers already holding typed adjacency. -/
def queueSearchCached {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (table : Adjacency entries) (memory : EpochMemory n) : SearchResult entries × EpochMemory n :=
  queueSearchByNeighbors entries s (readCell table) memory

theorem queue_search_cached_correct {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (table : Adjacency entries) (memory : EpochMemory n)
    (htable : AdjacencyCorrect entries table) (hmem : memory.Bounded) :
    SearchCorrect entries s (queueSearchCached entries s table memory).1 ∧
      (queueSearchCached entries s table memory).2.Bounded := by
  exact queue_search_neighbors_correct entries s (readCell table) memory htable hmem

end Flow
end Paper2
