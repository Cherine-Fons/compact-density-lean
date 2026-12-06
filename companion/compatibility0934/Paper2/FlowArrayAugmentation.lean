import Paper2.FlowPathAugmentation
import Paper2.FlowCriticalArcs

/-!
Array refinement of the semantic indexed-list augmentation. Each path step uses
an indexed array read and write; no list prefix is traversed per updated arc.
The scalar counters charge a declared unit-cost RAM model, not Lean's evaluator
or the byte cost of arbitrary-precision arithmetic. Initial and final array/list
conversion and the one capacity sum are charged separately by the caller.
-/

namespace Paper2
namespace Flow

theorem augment_at_lookup_formula (entries : List (Entry V)) (i : Nat)
    (backward : Bool) (delta : Nat) :
    augmentAt entries i backward delta =
      (entries[i]?).bind (fun e => (pushEntry e backward delta).map (fun e' => entries.set i e')) := by
  induction entries generalizing i with
  | nil => simp [augmentAt]
  | cons e es ih =>
    cases i with
    | zero => simp [augmentAt]
    | succ i =>
      rw [augmentAt, ih]
      cases he : es[i]? with
      | none => simp [he]
      | some a =>
        cases hp : pushEntry a backward delta <;> simp [he, hp]

def arrayAugmentAt (records : Array (Entry V)) (i : Nat)
    (backward : Bool) (delta : Nat) : Option (Array (Entry V)) :=
  (records[i]?).bind fun e =>
    (pushEntry e backward delta).map fun e' => records.setIfInBounds i e'

theorem array_augment_at_refines (records : Array (Entry V)) (i : Nat)
    (backward : Bool) (delta : Nat) :
    (arrayAugmentAt records i backward delta).map Array.toList =
      augmentAt records.toList i backward delta := by
  rw [augment_at_lookup_formula]
  cases h : records[i]? with
  | none => simp [arrayAugmentAt, h]
  | some e =>
    cases hp : pushEntry e backward delta <;> simp [arrayAugmentAt, h, hp]

/-- Per-step charge: indexed read, its validity test, direction test, numeric
comparison, arithmetic update, indexed write and constant branch/record work;
ten operations is a uniform bound for either accepted orientation. -/
def arrayAugmentPathCounted {entries : List (Entry V)}
    (records : Array (Entry V)) : List (Move entries) → Nat → Option (Array (Entry V)) × Nat
  | [], _ => (some records, 1)
  | m :: ms, delta =>
    match arrayAugmentAt records m.index.val m.backward delta with
    | none => (none, 10)
    | some middle =>
      let rest := arrayAugmentPathCounted middle ms delta
      (rest.1, 10 + rest.2)

theorem array_augment_path_refines {entries : List (Entry V)}
    (path : List (Move entries)) (records : Array (Entry V)) (delta : Nat) :
    (arrayAugmentPathCounted records path delta).1.map Array.toList =
      augmentPath records.toList path delta := by
  induction path generalizing records with
  | nil => simp [arrayAugmentPathCounted, augmentPath]
  | cons m ms ih =>
    have ha := array_augment_at_refines records m.index.val m.backward delta
    cases h : arrayAugmentAt records m.index.val m.backward delta with
    | none =>
      simp only [h, Option.map_none] at ha
      simp [arrayAugmentPathCounted, h, augmentPath, ← ha]
    | some middle =>
      simp only [h, Option.map_some] at ha
      simp [arrayAugmentPathCounted, h, augmentPath, ← ha, ih]

theorem array_augment_path_cost {entries : List (Entry V)}
    (path : List (Move entries)) (records : Array (Entry V)) (delta : Nat) :
    (arrayAugmentPathCounted records path delta).2 ≤ 10 * path.length + 1 := by
  induction path generalizing records with
  | nil => simp [arrayAugmentPathCounted]
  | cons m ms ih =>
    cases h : arrayAugmentAt records m.index.val m.backward delta with
    | none => simp only [arrayAugmentPathCounted, h, List.length_cons]; omega
    | some middle =>
      have hb := ih middle
      simp only [arrayAugmentPathCounted, h, List.length_cons]
      omega

def fastAugmentPath {entries : List (Entry V)} (path : List (Move entries))
    (delta : Nat) : Option (List (Entry V)) :=
  (arrayAugmentPathCounted entries.toArray path delta).1.map Array.toList

@[simp] theorem fast_augment_path_eq {entries : List (Entry V)}
    (path : List (Move entries)) (delta : Nat) :
    fastAugmentPath path delta = augmentPath entries path delta := by
  simpa [fastAugmentPath] using array_augment_path_refines path entries.toArray delta

/-- The snapshot is built once, before this recursive minimum scan. -/
def arrayBottleneckCounted {entries : List (Entry V)} (records : Array (Entry V))
    (base : Nat) : List (Move entries) → Nat × Nat
  | [] => (base, 1)
  | m :: ms =>
    match records[m.index.val]? with
    | none => (0, 4)
    | some e =>
      let rest := arrayBottleneckCounted records base ms
      (min (entryResidualCapacity e m.backward) rest.1, 8 + rest.2)

theorem array_bottleneck_refines {entries : List (Entry V)}
    (path : List (Move entries)) :
    (arrayBottleneckCounted entries.toArray (capacitySum (network entries) + 1) path).1 =
      bottleneck path := by
  induction path with
  | nil => rfl
  | cons m ms ih =>
    have hm := move_entry_get m
    simp only [arrayBottleneckCounted, List.getElem?_toArray, hm, ih, bottleneck]
    rfl

theorem array_bottleneck_cost {entries : List (Entry V)}
    (path : List (Move entries)) (records : Array (Entry V)) (base : Nat) :
    (arrayBottleneckCounted records base path).2 ≤ 8 * path.length + 1 := by
  induction path with
  | nil => simp [arrayBottleneckCounted]
  | cons m ms ih =>
    cases h : records[m.index.val]? with
    | none => simp only [arrayBottleneckCounted, h, List.length_cons]; omega
    | some e =>
      simp only [arrayBottleneckCounted, h, List.length_cons]
      omega

def fastBottleneck {entries : List (Entry V)} (path : List (Move entries)) : Nat :=
  (arrayBottleneckCounted entries.toArray (capacitySum (network entries) + 1) path).1

@[simp] theorem fast_bottleneck_eq {entries : List (Entry V)} (path : List (Move entries)) :
    fastBottleneck path = bottleneck path := array_bottleneck_refines path

end Flow
end Paper2
