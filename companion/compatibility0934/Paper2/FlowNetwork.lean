import Std

/-!
Directed capacitated networks represented by ordered arc records.
Zero capacities, self-loops and parallel records are allowed. Each record is a
separate arc; subsequent flow states retain that record identity. No numerical
capacity restriction is imposed by the representation.
-/

namespace Paper2
namespace Flow

structure Arc (V : Type) where
  tail : V
  head : V
  capacity : Nat
  deriving Repr, DecidableEq

def directedCrosses (U : V → Bool) (a : Arc V) : Bool :=
  U a.tail && !U a.head

def arcCutCapacity (U : V → Bool) (a : Arc V) : Nat :=
  if directedCrosses U a then a.capacity else 0

def directedCutCapacity (arcs : List (Arc V)) (U : V → Bool) : Nat :=
  (arcs.map (arcCutCapacity U)).sum

def capacitySum (arcs : List (Arc V)) : Nat := (arcs.map Arc.capacity).sum

@[simp] theorem directed_cut_nil (U : V → Bool) :
    directedCutCapacity [] U = 0 := rfl

@[simp] theorem directed_cut_cons (a : Arc V) (arcs : List (Arc V)) (U : V → Bool) :
    directedCutCapacity (a :: arcs) U = arcCutCapacity U a + directedCutCapacity arcs U := rfl

theorem directed_cut_append (as bs : List (Arc V)) (U : V → Bool) :
    directedCutCapacity (as ++ bs) U = directedCutCapacity as U + directedCutCapacity bs U := by
  simp [directedCutCapacity]

theorem directed_cut_le_capacity_sum (arcs : List (Arc V)) (U : V → Bool) :
    directedCutCapacity arcs U ≤ capacitySum arcs := by
  induction arcs with
  | nil => exact Nat.le_refl _
  | cons a arcs ih =>
    have ha : arcCutCapacity U a ≤ a.capacity := by
      simp only [arcCutCapacity]
      split <;> omega
    simp only [directed_cut_cons, capacitySum, List.map_cons, List.sum_cons] at *
    omega

theorem loop_cut_zero (a : Arc V) (h : a.tail = a.head) (U : V → Bool) :
    arcCutCapacity U a = 0 := by
  simp [arcCutCapacity, directedCrosses, h]

end Flow
end Paper2
