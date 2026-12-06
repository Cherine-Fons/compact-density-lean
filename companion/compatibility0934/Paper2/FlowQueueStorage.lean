import Paper2.FlowSearchResult
import Std

/-!
Executable RAM storage primitives for FIFO residual search: fixed-size vector
cells, indexed entry snapshots, cached outgoing record orientations, and a
two-list FIFO. The queue's reversal cost is charged explicitly and amortized
against its back stack. No adjacency filter is hidden inside a queue operation.
-/

namespace Paper2
namespace Flow

def readCell (a : Vector α n) (i : Fin n) : α := a[i.val]

def writeCell (a : Vector α n) (i : Fin n) (x : α) : Vector α n := a.set i.val x

@[simp] theorem read_write_same (a : Vector α n) (i : Fin n) (x : α) :
    readCell (writeCell a i x) i = x := by simp [readCell, writeCell]

@[simp] theorem read_write_other (a : Vector α n) (i j : Fin n) (x : α) (hne : j ≠ i) :
    readCell (writeCell a i x) j = readCell a j := by
  have hval : i.val ≠ j.val := by intro h; exact hne (Fin.ext h.symm)
  simp [readCell, writeCell, Vector.getElem_set_ne, hval]

theorem read_write (a : Vector α n) (i j : Fin n) (x : α) :
    readCell (writeCell a i x) j = if j = i then x else readCell a j := by
  by_cases h : j = i
  · subst j; simp
  · simp [h, read_write_other a i j x h]

def entrySnapshot (entries : List (Entry V)) : Vector (Entry V) entries.length :=
  ⟨entries.toArray, by simp⟩

/-- Constant-index array lookup used by the RAM search; its meaning equals the
original indexed record. The list lookup occurs only in the specification. -/
def snapshotEntry {entries : List (Entry V)} (records : Vector (Entry V) entries.length)
    (m : Move entries) : Entry V :=
  readCell records m.index

@[simp] theorem snapshot_entry_eq {entries : List (Entry V)} (m : Move entries) :
    snapshotEntry (entrySnapshot entries) m = m.entry := by simp [snapshotEntry, entrySnapshot, readCell, Move.entry]

def snapshotTail {entries : List (Entry V)} (records : Vector (Entry V) entries.length)
    (m : Move entries) : V :=
  moveTail (snapshotEntry records m) m.backward

def snapshotHead {entries : List (Entry V)} (records : Vector (Entry V) entries.length)
    (m : Move entries) : V :=
  moveHead (snapshotEntry records m) m.backward

def snapshotCapacity {entries : List (Entry V)} (records : Vector (Entry V) entries.length)
    (m : Move entries) : Nat :=
  if m.backward then (snapshotEntry records m).amount
  else (snapshotEntry records m).arc.capacity - (snapshotEntry records m).amount

@[simp] theorem snapshot_tail_eq {entries : List (Entry V)} (m : Move entries) :
    snapshotTail (entrySnapshot entries) m = m.tail := by simp [snapshotTail, Move.tail]

@[simp] theorem snapshot_head_eq {entries : List (Entry V)} (m : Move entries) :
    snapshotHead (entrySnapshot entries) m = m.head := by simp [snapshotHead, Move.head]

@[simp] theorem snapshot_capacity_eq {entries : List (Entry V)} (m : Move entries) :
    snapshotCapacity (entrySnapshot entries) m = m.residualCapacity := by simp [snapshotCapacity, Move.residualCapacity]

abbrev Adjacency {n : Nat} (entries : List (Entry (Fin n))) :=
  Vector (List (Move entries)) n

/-- One indexed move is consed into its actual tail bucket. -/
def cacheOne {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length)
    (table : Adjacency entries) (m : Move entries) : Adjacency entries :=
  writeCell table (snapshotTail records m) (m :: readCell table (snapshotTail records m))

/-- A single traversal builds adjacency; no per-vertex scan or edge expansion. -/
def cacheMoves {n : Nat} {entries : List (Entry (Fin n))}
    (records : Vector (Entry (Fin n)) entries.length) :
    List (Move entries) → Adjacency entries → Adjacency entries
  | [], table => table
  | m :: ms, table => cacheMoves records ms (cacheOne records table m)

def buildAdjacency {n : Nat} (entries : List (Entry (Fin n))) : Adjacency entries :=
  cacheMoves (entrySnapshot entries) (allMoves entries) (Vector.replicate n [])

theorem mem_cache_one {n : Nat} {entries : List (Entry (Fin n))}
    (table : Adjacency entries) (a m : Move entries) (v : Fin n) :
    a ∈ readCell (cacheOne (entrySnapshot entries) table m) v ↔
      a ∈ readCell table v ∨ (a = m ∧ m.tail = v) := by
  simp only [cacheOne, snapshot_tail_eq, read_write]
  by_cases h : v = m.tail
  · subst v
    simp only [ite_true, List.mem_cons]
    simp [or_comm]
  · simp [h, Ne.symm h]

theorem mem_cache_moves {n : Nat} {entries : List (Entry (Fin n))}
    (ms : List (Move entries)) (table : Adjacency entries) (a : Move entries) (v : Fin n) :
    a ∈ readCell (cacheMoves (entrySnapshot entries) ms table) v ↔
      a ∈ readCell table v ∨ (a ∈ ms ∧ a.tail = v) := by
  induction ms generalizing table with
  | nil => simp [cacheMoves]
  | cons m ms ih =>
    rw [cacheMoves, ih, mem_cache_one]
    simp only [List.mem_cons]
    constructor
    · intro h
      rcases h with (h | ⟨heq, ht⟩) | ⟨hm, ht⟩
      · exact Or.inl h
      · subst a; exact Or.inr ⟨Or.inl rfl, ht⟩
      · exact Or.inr ⟨Or.inr hm, ht⟩
    · intro h
      rcases h with h | ⟨heq | hm, ht⟩
      · exact Or.inl (Or.inl h)
      · subst a; exact Or.inl (Or.inr ⟨rfl, ht⟩)
      · exact Or.inr ⟨hm, ht⟩

/-- The cached bucket is exactly all original indexed orientations with that tail. -/
theorem build_adjacency_exact {n : Nat} (entries : List (Entry (Fin n)))
    (m : Move entries) (v : Fin n) :
    m ∈ readCell (buildAdjacency entries) v ↔ m.tail = v := by
  rw [buildAdjacency, mem_cache_moves]
  simp [readCell, mem_all_moves]

/-- Exact number of fixed-record insertions made by the adjacency builder. -/
theorem adjacency_insertion_count {n : Nat} (entries : List (Entry (Fin n))) :
    (allMoves entries).length = 2 * entries.length := all_moves_length entries

structure FIFO (α : Type) where
  front : List α
  back : List α

def FIFO.contents (q : FIFO α) : List α := q.front ++ q.back.reverse

def FIFO.empty : FIFO α := ⟨[], []⟩

def FIFO.enqueue (q : FIFO α) (x : α) : FIFO α := ⟨q.front, x :: q.back⟩

def FIFO.dequeue (q : FIFO α) : Option (α × FIFO α) :=
  match q.front with
  | x :: xs => some (x, ⟨xs, q.back⟩)
  | [] => match q.back.reverse with
    | [] => none
    | x :: xs => some (x, ⟨xs, []⟩)

def FIFO.transferCost (q : FIFO α) : Nat :=
  if q.front.isEmpty then q.back.length else 0

@[simp] theorem fifo_empty_contents : (FIFO.empty : FIFO α).contents = [] := rfl

@[simp] theorem fifo_enqueue_contents (q : FIFO α) (x : α) :
    (q.enqueue x).contents = q.contents ++ [x] := by
  simp [FIFO.enqueue, FIFO.contents, List.append_assoc]

theorem fifo_dequeue_none_iff (q : FIFO α) : q.dequeue = none ↔ q.contents = [] := by
  cases q with
  | mk front back =>
    cases front with
    | nil => cases hr : back.reverse <;> simp [FIFO.dequeue, FIFO.contents, hr]
    | cons x xs => simp [FIFO.dequeue, FIFO.contents]

theorem fifo_dequeue_contents (q q' : FIFO α) (x : α)
    (h : q.dequeue = some (x, q')) : q.contents = x :: q'.contents := by
  cases q with
  | mk front back =>
    cases front with
    | nil =>
      cases hr : back.reverse with
      | nil => simp [FIFO.dequeue, hr] at h
      | cons a as =>
        simp only [FIFO.dequeue, hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [FIFO.contents, hr]
    | cons a as =>
      simp only [FIFO.dequeue, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

/-- Reversing a back stack consumes only its saved enqueue credits. -/
theorem fifo_dequeue_amortized (q q' : FIFO α) (x : α)
    (h : q.dequeue = some (x, q')) :
    q.transferCost + q'.back.length ≤ q.back.length := by
  cases q with
  | mk front back =>
    cases front with
    | nil =>
      cases hr : back.reverse with
      | nil => simp [FIFO.dequeue, hr] at h
      | cons a as =>
        simp only [FIFO.dequeue, hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [FIFO.transferCost]
    | cons a as =>
      simp only [FIFO.dequeue, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [FIFO.transferCost]

end Flow
end Paper2
