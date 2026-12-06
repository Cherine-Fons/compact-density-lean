import Paper2.SignRouting
import Paper2.AtomicFamilies

/-!
Forced source/sink contraction as an actual map onto source, sink and free
vertices. The free-vertex subtype avoids spurious unused copies of forced
vertices. Loops may remain as records: their cut contribution is proved zero.
-/

namespace Paper2

def ForcedDisjoint {n : Nat} (I O : List (Fin n)) : Prop :=
  ∀ v, v ∈ I → v ∈ O → False

abbrev FreeVertex {n : Nat} (I O : List (Fin n)) :=
  {v : Fin n // v ∉ I ∧ v ∉ O}

inductive ContractVertex {n : Nat} (I O : List (Fin n)) where
  | source
  | sink
  | free (v : FreeVertex I O)
  deriving DecidableEq

def contractRoutedVertex {n : Nat} (I O : List (Fin n)) :
    RoutedVertex n → ContractVertex I O
  | .source => .source
  | .sink => .sink
  | .original v =>
      if hi : v ∈ I then .source
      else if ho : v ∈ O then .sink
      else .free ⟨v,hi,ho⟩

def ContractSourceShore {n : Nat} {I O : List (Fin n)}
    (X : ContractVertex I O → Bool) : Prop := X .source = true ∧ X .sink = false

def descendShore {n : Nat} (I O : List (Fin n)) (U : Shore n) :
    ContractVertex I O → Bool
  | .source => true
  | .sink => false
  | .free v => U v.val

def liftShore {n : Nat} (I O : List (Fin n))
    (X : ContractVertex I O → Bool) : Shore n :=
  fun v => X (contractRoutedVertex I O (.original v))

theorem descend_source_shore {n : Nat} (I O : List (Fin n)) (U : Shore n) :
    ContractSourceShore (descendShore I O U) := ⟨rfl,rfl⟩

theorem lift_forced_inside {n : Nat} (I O : List (Fin n))
    (X : ContractVertex I O → Bool) (hX : ContractSourceShore X) :
    ∀ v ∈ I, liftShore I O X v = true := by
  intro v hv
  simp [liftShore, contractRoutedVertex, hv, hX.1]

theorem lift_forced_outside {n : Nat} (I O : List (Fin n))
    (hd : ForcedDisjoint I O) (X : ContractVertex I O → Bool)
    (hX : ContractSourceShore X) : ∀ v ∈ O, liftShore I O X v = false := by
  intro v hv
  have hi : v ∉ I := fun h => hd v h hv
  simp [liftShore, contractRoutedVertex, hi, hv, hX.2]

theorem lift_descend_shore {n : Nat} (I O : List (Fin n)) (U : Shore n)
    (hI : ∀ v ∈ I, U v = true) (hO : ∀ v ∈ O, U v = false) :
    liftShore I O (descendShore I O U) = U := by
  funext v
  by_cases hi : v ∈ I
  · simp [liftShore, contractRoutedVertex, descendShore, hi, hI v hi]
  · by_cases ho : v ∈ O
    · simp [liftShore, contractRoutedVertex, descendShore, hi, ho, hO v ho]
    · simp [liftShore, contractRoutedVertex, descendShore, hi, ho]

theorem descend_lift_shore {n : Nat} (I O : List (Fin n))
    (X : ContractVertex I O → Bool) (hX : ContractSourceShore X) :
    descendShore I O (liftShore I O X) = X := by
  funext v
  cases v with
  | source => exact hX.1.symm
  | sink => exact hX.2.symm
  | free v => simp [descendShore, liftShore, contractRoutedVertex, v.property]

/-- All contracted vertices have a preimage; there are no phantom free labels. -/
theorem contract_surjective {n : Nat} (I O : List (Fin n))
    (w : ContractVertex I O) : ∃ v, contractRoutedVertex I O v = w := by
  cases w with
  | source => exact ⟨.source,rfl⟩
  | sink => exact ⟨.sink,rfl⟩
  | free v => exact ⟨.original v.val, by simp [contractRoutedVertex, v.property]⟩

private theorem composed_source_shore {n : Nat} (I O : List (Fin n)) (U : Shore n)
    (hI : ∀ v ∈ I, U v = true) (hO : ∀ v ∈ O, U v = false) :
    (fun v => descendShore I O U (contractRoutedVertex I O v)) = sourceShore U := by
  funext v
  cases v with
  | source => rfl
  | sink => rfl
  | original v => exact congrFun (lift_descend_shore I O U hI hO) v

def contractEdges {n : Nat} (I O : List (Fin n))
    (es : List (Cut.Edge (RoutedVertex n))) : List (Cut.Edge (ContractVertex I O)) :=
  es.map (Cut.mapEdge (contractRoutedVertex I O))

theorem contraction_preserves_cut {n : Nat} (I O : List (Fin n))
    (es : List (Cut.Edge (RoutedVertex n))) (U : Shore n)
    (hI : ∀ v ∈ I, U v = true) (hO : ∀ v ∈ O, U v = false) :
    Cut.capacity (contractEdges I O es) (descendShore I O U) =
      Cut.capacity es (sourceShore U) := by
  rw [contractEdges, Cut.capacity_map, composed_source_shore I O U hI hO]

theorem contraction_lift_cut {n : Nat} (I O : List (Fin n))
    (es : List (Cut.Edge (RoutedVertex n)))
    (X : ContractVertex I O → Bool) (hX : ContractSourceShore X) :
    Cut.capacity (contractEdges I O es) X =
      Cut.capacity es (sourceShore (liftShore I O X)) := by
  rw [contractEdges, Cut.capacity_map]
  congr 1
  funext v
  cases v with
  | source => exact hX.1
  | sink => exact hX.2
  | original v => rfl

theorem contracted_edge_count {n : Nat} (I O : List (Fin n))
    (es : List (Cut.Edge (RoutedVertex n))) :
    (contractEdges I O es).length = es.length := by simp [contractEdges]

end Paper2
