import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
Cut-tree algebra used by the Letchford--Reinelt--Theis scan. The cut expansion
is the dual-basis identity for fundamental tree shores. Its two consequences
below replace any unproved appeal to an odd-edge or path-crossing lemma.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math.LRT

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

theorem bit_ne_zero (a : Bool) : bit a ≠ 0 ↔ a = true := by cases a <;> decide

theorem bit_eq_zero (a : Bool) : bit a = 0 ↔ a = false := by cases a <;> decide

/-- The supplied position of every record.  Enumeration evaluates the inverse
at consecutive finite indices, so optimizer ties have a specified order. -/
structure InputOrder (α : Type*) where
  size : Nat
  index : α ≃ Fin size

def InputOrder.items {α : Type*} (o : InputOrder α) : List α :=
  List.ofFn o.index.symm

@[simp] theorem InputOrder.mem_items {α : Type*} (o : InputOrder α) (a : α) :
    a ∈ o.items := by
  exact List.mem_ofFn.mpr ⟨o.index a, o.index.symm_apply_apply a⟩

@[simp] theorem InputOrder.length_items {α : Type*} [Fintype α] (o : InputOrder α) :
    o.items.length = Fintype.card α := by
  simpa [InputOrder.items] using (Fintype.card_congr o.index).symm

@[simp] theorem InputOrder.sum_items {α A : Type*} [Fintype α] [AddCommMonoid A]
    (o : InputOrder α) (f : α → A) : (o.items.map f).sum = ∑ a, f a := by
  simpa [InputOrder.items, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    using o.index.symm.sum_comp f

def InputOrder.natural (n : Nat) : InputOrder (Fin n) := ⟨n, Equiv.refl _⟩

@[simp] theorem InputOrder.natural_items (n : Nat) :
    (InputOrder.natural n).items = List.finRange n := rfl

structure CutBasis (V I : Type*) [Fintype I] where
  order : InputOrder I
  root : V
  left : I → V
  right : I → V
  shore : I → V → Bool
  expansion : ∀ (U : V → Bool) (v : V),
    bit (U v) + bit (U root) =
      ∑ i, bit (xor (U (left i)) (U (right i))) * bit (shore i v)

def cutParity {V : Type*} [Fintype V] (T U : V → Bool) : ZMod 2 :=
  ∑ v, bit (T v) * bit (U v)

def linearParity {V : Type*} [Fintype V] (T : V → ZMod 2) (U : V → Bool) : ZMod 2 :=
  ∑ v, T v * bit (U v)

theorem cut_basis_separating_edge {V I : Type*} [Fintype I]
    (B : CutBasis V I) (U : V → Bool) (u v : V)
    (huv : xor (U u) (U v) = true) :
    ∃ i, xor (U (B.left i)) (U (B.right i)) = true ∧
      xor (B.shore i u) (B.shore i v) = true := by
  classical
  by_contra hn
  push Not at hn
  have hs : (∑ i, bit (xor (U (B.left i)) (U (B.right i))) * bit (B.shore i u)) =
      ∑ i, bit (xor (U (B.left i)) (U (B.right i))) * bit (B.shore i v) := by
    apply Finset.sum_congr rfl
    intro i _
    cases hc : xor (U (B.left i)) (U (B.right i)) with
    | false => simp [bit]
    | true =>
      have h := hn i hc
      have he : B.shore i u = B.shore i v := by
        cases ha : B.shore i u <;> cases hb : B.shore i v <;> simp_all
      rw [he]
  rw [← B.expansion U u, ← B.expansion U v] at hs
  have hb : bit (U u) = bit (U v) := add_right_cancel hs
  cases ha : U u <;> cases hb' : U v <;> simp_all [bit]

theorem cut_basis_parity_expansion {V I : Type*} [Fintype V] [Fintype I]
    (B : CutBasis V I) (T U : V → Bool) (heven : (∑ v, bit (T v)) = 0) :
    cutParity T U = ∑ i, bit (xor (U (B.left i)) (U (B.right i))) * cutParity T (B.shore i) := by
  have hs : (∑ v, bit (T v) * (bit (U v) + bit (U B.root))) =
      ∑ v, bit (T v) *
        (∑ i, bit (xor (U (B.left i)) (U (B.right i))) * bit (B.shore i v)) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [B.expansion]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, heven, zero_mul, add_zero] at hs
  unfold cutParity
  rw [hs]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- An odd shore crosses a tree edge whose fundamental shore is also odd. -/
theorem cut_basis_odd_edge {V I : Type*} [Fintype V] [Fintype I]
    (B : CutBasis V I) (T U : V → Bool) (heven : (∑ v, bit (T v)) = 0)
    (hodd : cutParity T U ≠ 0) :
    ∃ i, xor (U (B.left i)) (U (B.right i)) = true ∧ cutParity T (B.shore i) ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  have hs : (∑ i, bit (xor (U (B.left i)) (U (B.right i))) * cutParity T (B.shore i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases hc : xor (U (B.left i)) (U (B.right i)) with
    | false => simp [bit]
    | true => simp [hn i hc]
  exact hodd ((cut_basis_parity_expansion B T U heven).trans hs)

theorem cut_basis_linear_parity_expansion {V I : Type*} [Fintype V] [Fintype I]
    (B : CutBasis V I) (T : V → ZMod 2) (U : V → Bool) (heven : (∑ v, T v) = 0) :
    linearParity T U = ∑ i, bit (xor (U (B.left i)) (U (B.right i))) * linearParity T (B.shore i) := by
  have hs : (∑ v, T v * (bit (U v) + bit (U B.root))) =
      ∑ v, T v *
        (∑ i, bit (xor (U (B.left i)) (U (B.right i))) * bit (B.shore i v)) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [B.expansion]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, heven, zero_mul, add_zero] at hs
  unfold linearParity
  rw [hs]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem cut_basis_linear_odd_edge {V I : Type*} [Fintype V] [Fintype I]
    (B : CutBasis V I) (T : V → ZMod 2) (U : V → Bool) (heven : (∑ v, T v) = 0)
    (hodd : linearParity T U ≠ 0) :
    ∃ i, xor (U (B.left i)) (U (B.right i)) = true ∧ linearParity T (B.shore i) ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  have hs : (∑ i, bit (xor (U (B.left i)) (U (B.right i))) * linearParity T (B.shore i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases hc : xor (U (B.left i)) (U (B.right i)) with
    | false => simp [bit]
    | true => simp [hn i hc]
  exact hodd ((cut_basis_linear_parity_expansion B T U heven).trans hs)

end Paper2Math.LRT
