import Paper2Math.LRTNormalization
import Paper2.WholeClassEncoding
import Paper2.WholeClassIndex
import Paper2.WholeClassResidual
import Mathlib.Algebra.BigOperators.Option

/-!
The actual augmented compact graph for whole-class blossom separation. The
extra vertex is `none`; support records and root spokes have distinct edge
types. Even-multiplicity support records have their cheaper cost fixed and
their parity alternative forbidden. No finite number represents infinity.
-/

noncomputable section
open scoped BigOperators
namespace Paper2Math.LRTWholeClass
open Paper2
open Paper2.WholeClass
open Paper2Math.LRT

abbrev Vertex (n : Nat) := Option (Fin n)
abbrev Edge {n : Nat} (G : CompactInstance n) := Sum (Fin G.support.length) (Fin n)

def oddEdge {n : Nat} (G : CompactInstance n) (i : Fin G.support.length) : Bool :=
  decide ((edgeAt G i).multiplicity % 2 = 1)

def cost0 {n : Nat} (G : CompactInstance n) (nu : Int) (i : Fin G.support.length) : Nat :=
  (nu*((edgeAt G i).multiplicity : Int)).toNat

def cost1 {n : Nat} (G : CompactInstance n) (mu nu : Int) (i : Fin G.support.length) : Nat :=
  ((mu-nu)*((edgeAt G i).multiplicity : Int)).toNat

def cheap {n : Nat} (G : CompactInstance n) (mu nu : Int) (i : Fin G.support.length) : Bool :=
  decide (cost1 G mu nu i < cost0 G nu i)

def model {n : Nat} (G : CompactInstance n) (mu nu : Int) : OriginalInstance (Vertex n) (Edge G) where
  order := ⟨G.support.length+n, finSumFinEquiv⟩
  left
    | .inl i => some (edgeAt G i).u
    | .inr v => some v
  right
    | .inl i => some (edgeAt G i).v
    | .inr _ => none
  cost0
    | .inl i => if oddEdge G i then cost0 G nu i else min (cost0 G nu i) (cost1 G mu nu i)
    | .inr v => (clearedDegreeCost G mu nu v).toNat
  cost1
    | .inl i => if oddEdge G i then cost1 G mu nu i else 0
    | .inr _ => 0
  allowed
    | .inl i => oddEdge G i
    | .inr _ => false
  terminal
    | some v => (G.capacity v : ZMod 2)
    | none => ∑ v, (G.capacity v : ZMod 2)

def rootOut {n : Nat} (U : Vertex n → Bool) : Vertex n → Bool := fun v => xor (U v) (U none)
def project {n : Nat} (U : Vertex n → Bool) : Shore n := fun v => U (some v)
def lift {n : Nat} (U : Shore n) : Vertex n → Bool
  | none => false
  | some v => U v

theorem terminal_even {n : Nat} (G : CompactInstance n) (mu nu : Int) :
    (∑ v, (model G mu nu).terminal v) = 0 := by
  simp only [Fintype.sum_option, model]
  exact CharTwo.add_self_eq_zero _

theorem root_out_root {n : Nat} (U : Vertex n → Bool) : rootOut U none = false := by
  unfold rootOut
  cases U none <;> rfl

theorem root_out_crossing {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (e : Edge G) :
    crossing (reduced (model G mu nu)) (rootOut U) e =
      crossing (reduced (model G mu nu)) U e := by
  unfold crossing rootOut
  cases U ((reduced (model G mu nu)).left e) <;>
    cases U ((reduced (model G mu nu)).right e) <;> cases U none <;> rfl

theorem root_out_parity {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) :
    linearParity (model G mu nu).terminal (rootOut U) =
      linearParity (model G mu nu).terminal U := by
  unfold linearParity rootOut
  simp_rw [bit_xor, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [terminal_even, zero_mul, add_zero]

theorem root_out_blossom {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (F : Finset (Edge G)) :
    OriginalBlossom (model G mu nu) (rootOut U) F ↔
      OriginalBlossom (model G mu nu) U F := by
  simp only [OriginalBlossom, AllowedFlips, root_out_crossing, root_out_parity]

theorem root_out_cost {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (F : Finset (Edge G)) :
    originalCost (model G mu nu) (rootOut U) F = originalCost (model G mu nu) U F := by
  simp only [originalCost, root_out_crossing]

theorem support_crossing {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (i : Fin G.support.length) :
    crossing (reduced (model G mu nu)) U (.inl i) = edgeCrosses (project U) (edgeAt G i) := rfl

theorem spoke_crossing {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (hroot : U none = false) (v : Fin n) :
    crossing (reduced (model G mu nu)) U (.inr v) = project U v := by
  change xor (U (some v)) (U none) = U (some v)
  rw [hroot]
  cases U (some v) <;> rfl

theorem project_lift {n : Nat} (U : Shore n) : project (lift U) = U := rfl

theorem lift_project {n : Nat} (U : Vertex n → Bool) (hroot : U none = false) :
    lift (project U) = U := by
  funext v
  cases v with
  | none => exact hroot.symm
  | some v => rfl

theorem allowed_support {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (F : Finset (Edge G))
    (hF : AllowedFlips (reduced (model G mu nu)) U F) (e : Edge G) (he : e ∈ F) :
    ∃ i : Fin G.support.length, e = .inl i ∧ oddEdge G i = true ∧
      edgeCrosses (project U) (edgeAt G i) = true := by
  have hh := hF e he
  cases e with
  | inl i => exact ⟨i, rfl, hh.1, hh.2⟩
  | inr v => simpa [reduced, model] using hh.1

end Paper2Math.LRTWholeClass
