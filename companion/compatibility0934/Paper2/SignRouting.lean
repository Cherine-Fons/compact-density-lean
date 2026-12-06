import Paper2.BinaryIncidence
import Paper2.FlowNetwork

/-!
An explicit nonnegative undirected sign-routing network and its directed image.
Every support edge is retained as one record; each vertex contributes one spoke
(possibly of capacity zero). No copies are expanded. Contraction and parity are
separate constructions. This module proves cut semantics, not an optimizer.
-/

namespace Paper2
namespace Cut

structure Edge (V : Type) where
  left : V
  right : V
  capacity : Nat

def crosses (U : V → Bool) (e : Edge V) : Bool := xor (U e.left) (U e.right)
def edgeValue (U : V → Bool) (e : Edge V) : Nat := if crosses U e then e.capacity else 0
def capacity (es : List (Edge V)) (U : V → Bool) : Nat := (es.map (edgeValue U)).sum

theorem capacity_append (es fs : List (Edge V)) (U : V → Bool) :
    capacity (es ++ fs) U = capacity es U + capacity fs U := by
  simp [capacity]

def mapEdge (f : V → W) (e : Edge V) : Edge W := ⟨f e.left, f e.right, e.capacity⟩

theorem capacity_map (f : V → W) (es : List (Edge V)) (U : W → Bool) :
    capacity (es.map (mapEdge f)) U = capacity es (fun v => U (f v)) := by
  unfold capacity
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro e _
  rfl

/-- Loops have zero contribution to every cut, including after a contraction. -/
theorem loop_zero (U : V → Bool) (v : V) (a : Nat) :
    edgeValue U ⟨v,v,a⟩ = 0 := by
  cases h : U v <;> simp [edgeValue, crosses, h]

/-- Cut submodularity is proved edgewise from all endpoint membership cases. -/
theorem edge_submodular (e : Edge V) (U W : V → Bool) :
    edgeValue (fun v => U v && W v) e + edgeValue (fun v => U v || W v) e ≤
      edgeValue U e + edgeValue W e := by
  cases hu : U e.left <;> cases hv : U e.right <;>
    cases hw : W e.left <;> cases hx : W e.right <;>
    simp [edgeValue, crosses, hu, hv, hw, hx]

theorem capacity_submodular (es : List (Edge V)) (U W : V → Bool) :
    capacity es (fun v => U v && W v) + capacity es (fun v => U v || W v) ≤
      capacity es U + capacity es W := by
  induction es with
  | nil => simp [capacity]
  | cons e es ih =>
    have he := edge_submodular e U W
    simp only [capacity, List.map_cons, List.sum_cons] at *
    omega

def directedPair (e : Edge V) : List (Flow.Arc V) :=
  [⟨e.left,e.right,e.capacity⟩,⟨e.right,e.left,e.capacity⟩]

def directedImage (es : List (Edge V)) : List (Flow.Arc V) := es.flatMap directedPair

theorem directed_pair_cut (e : Edge V) (U : V → Bool) :
    Flow.directedCutCapacity (directedPair e) U = edgeValue U e := by
  cases hu : U e.left <;> cases hv : U e.right <;>
    simp [Flow.directedCutCapacity, Flow.arcCutCapacity, Flow.directedCrosses,
      directedPair, edgeValue, crosses, hu, hv]

theorem directed_image_cut (es : List (Edge V)) (U : V → Bool) :
    Flow.directedCutCapacity (directedImage es) U = capacity es U := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [directedImage, List.flatMap_cons]
    rw [Flow.directed_cut_append, directed_pair_cut]
    simpa [directedImage, capacity] using congrArg (fun x => edgeValue U e + x) ih

theorem directed_image_length (es : List (Edge V)) :
    (directedImage es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [directedImage, directedPair] at *; omega

end Cut

inductive RoutedVertex (n : Nat) where
  | source
  | sink
  | original (v : Fin n)
  deriving DecidableEq

def sourceShore {n : Nat} (U : Shore n) : RoutedVertex n → Bool
  | .source => true
  | .sink => false
  | .original v => U v

def routedVertices (n : Nat) : List (RoutedVertex n) :=
  .source :: .sink :: (List.finRange n).map RoutedVertex.original

theorem routed_vertices_length (n : Nat) : (routedVertices n).length = n+2 := by
  simp [routedVertices]

def supportCutEdge {n : Nat} (a : Nat) (e : SupportEdge n) : Cut.Edge (RoutedVertex n) :=
  ⟨.original e.u, .original e.v, a * e.multiplicity⟩

def negativePart (g : Int) : Nat := if g < 0 then g.natAbs else 0

def signedSpoke {n : Nat} (gamma : Fin n → Int) (v : Fin n) : Cut.Edge (RoutedVertex n) :=
  if gamma v < 0 then ⟨.source,.original v,(gamma v).natAbs⟩
  else ⟨.original v,.sink,(gamma v).natAbs⟩

def negativeShift {n : Nat} (gamma : Fin n → Int) : Nat :=
  ((List.finRange n).map (fun v => negativePart (gamma v))).sum

def signRoutedEdges {n : Nat} (G : CompactInstance n) (a : Nat)
    (gamma : Fin n → Int) : List (Cut.Edge (RoutedVertex n)) :=
  G.support.map (supportCutEdge a) ++ (List.finRange n).map (signedSpoke gamma)

def modularShoreSum {n : Nat} (gamma : Fin n → Int) (U : Shore n) : Int :=
  ((selectedVertices U).map gamma).sum

def signedObjective {n : Nat} (G : CompactInstance n) (a : Nat)
    (gamma : Fin n → Int) (U : Shore n) : Int :=
  (a : Int) * (boundaryMultiplicity G.support U : Int) + modularShoreSum gamma U

private theorem support_cut_edge_value {n : Nat} (a : Nat) (e : SupportEdge n) (U : Shore n) :
    Cut.edgeValue (sourceShore U) (supportCutEdge a e) = a * edgeBoundaryCount U e := by
  cases hu : U e.u <;> cases hv : U e.v <;>
    simp [Cut.edgeValue, Cut.crosses, sourceShore, supportCutEdge,
      edgeBoundaryCount, edgeCrosses, hu, hv]

theorem support_cut_capacity {n : Nat} (a : Nat) (es : List (SupportEdge n)) (U : Shore n) :
    Cut.capacity (es.map (supportCutEdge a)) (sourceShore U) = a * boundaryMultiplicity es U := by
  induction es with
  | nil => simp [Cut.capacity, boundaryMultiplicity]
  | cons e es ih =>
    simp only [List.map_cons, Cut.capacity, List.sum_cons, boundaryMultiplicity] at *
    rw [support_cut_edge_value, ih, Nat.mul_add]

/-- The local spoke identity includes exactly the shift from its negative term. -/
theorem signed_spoke_identity {n : Nat} (gamma : Fin n → Int) (v : Fin n) (U : Shore n) :
    (Cut.edgeValue (sourceShore U) (signedSpoke gamma v) : Int) =
      (if U v then gamma v else 0) + (negativePart (gamma v) : Int) := by
  by_cases hg : gamma v < 0
  · have ha := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hg)
    cases hu : U v <;>
      simp [Cut.edgeValue, Cut.crosses, sourceShore, signedSpoke, negativePart, hg, hu, ha] <;> omega
  · have ha := Int.natAbs_of_nonneg (Int.le_of_not_gt hg)
    cases hu : U v <;>
      simp [Cut.edgeValue, Cut.crosses, sourceShore, signedSpoke, negativePart, hg, hu, ha]

private theorem signed_spoke_sum {n : Nat} (vs : List (Fin n))
    (gamma : Fin n → Int) (U : Shore n) :
    (Cut.capacity (vs.map (signedSpoke gamma)) (sourceShore U) : Int) =
      ((vs.filter U).map gamma).sum + ((vs.map (fun v => negativePart (gamma v))).sum : Nat) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv := signed_spoke_identity gamma v U
    cases hu : U v <;>
      simp [Cut.capacity, List.map_cons, hu, Int.natCast_add] at * <;> omega

/-- The exact sign-routed cut identity for every shore. All capacities are Nat. -/
theorem sign_routing_identity {n : Nat} (G : CompactInstance n) (a : Nat)
    (gamma : Fin n → Int) (U : Shore n) :
    (Cut.capacity (signRoutedEdges G a gamma) (sourceShore U) : Int) =
      signedObjective G a gamma U + (negativeShift gamma : Int) := by
  rw [signRoutedEdges, Cut.capacity_append, support_cut_capacity, Int.natCast_add,
    signed_spoke_sum]
  simp [signedObjective, modularShoreSum, negativeShift, selectedVertices,
    Int.natCast_mul, Int.add_assoc]

/-- The additive shift is independent of the shore, so every comparison is exact. -/
theorem sign_routing_order_iff {n : Nat} (G : CompactInstance n) (a : Nat)
    (gamma : Fin n → Int) (U W : Shore n) :
    Cut.capacity (signRoutedEdges G a gamma) (sourceShore U) ≤
      Cut.capacity (signRoutedEdges G a gamma) (sourceShore W) ↔
    signedObjective G a gamma U ≤ signedObjective G a gamma W := by
  have hu := sign_routing_identity G a gamma U
  have hw := sign_routing_identity G a gamma W
  omega

theorem sign_routing_minimizers {n : Nat} (G : CompactInstance n) (a : Nat)
    (gamma : Fin n → Int) (family : Shore n → Prop) (U : Shore n) :
    (family U ∧ ∀ W, family W → signedObjective G a gamma U ≤ signedObjective G a gamma W) ↔
    (family U ∧ ∀ W, family W → Cut.capacity (signRoutedEdges G a gamma) (sourceShore U) ≤
      Cut.capacity (signRoutedEdges G a gamma) (sourceShore W)) := by
  simp only [sign_routing_order_iff]

theorem sign_routed_edge_count {n : Nat} (G : CompactInstance n) (a : Nat)
    (gamma : Fin n → Int) : (signRoutedEdges G a gamma).length = G.support.length + n := by
  simp [signRoutedEdges]

theorem sign_routed_directed_arc_count {n : Nat} (G : CompactInstance n) (a : Nat)
    (gamma : Fin n → Int) :
    (Cut.directedImage (signRoutedEdges G a gamma)).length = 2 * (G.support.length+n) := by
  rw [Cut.directed_image_length, sign_routed_edge_count]

end Paper2
