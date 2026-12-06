import Paper2Math.GomoryHuConstruction
import Paper2Math.LRTCutBasis

/-! The exact cut basis required by LRT is constructed from the actual
Gomory--Hu execution. No basis, path, parity, or cut-tree hypothesis remains. -/
noncomputable section
open scoped BigOperators
namespace Paper2Math.GomoryHu
open Paper2 Paper2.GR

theorem bit_and (a b : Bool) : LRT.bit (a && b) = LRT.bit a * LRT.bit b := by
  cases a <;> cases b <;> decide

theorem bit_expansion {n : Nat} (es : List (TreeEdge n)) (U : Shore n) (u v : Fin n) :
    LRT.bit (expansion es U u v) =
      ∑ i : Fin es.length, LRT.bit (xor (U es[i].left) (U es[i].right)) *
        LRT.bit (xor (es[i].shore u) (es[i].shore v)) := by
  induction es with
  | nil => simp [expansion, xorFold, LRT.bit]
  | cons e es ih =>
    change LRT.bit (expansion (e :: es) U u v) =
      ∑ i : Fin (es.length + 1), LRT.bit (xor (U (e :: es)[i].left) (U (e :: es)[i].right)) *
        LRT.bit (xor ((e :: es)[i].shore u) ((e :: es)[i].shore v))
    rw [Fin.sum_univ_succ]
    change LRT.bit (xor (xor (U e.left) (U e.right) && xor (e.shore u) (e.shore v))
      (expansion es U u v)) = _
    rw [LRT.bit_xor, bit_and, ih]
    rfl

def fullCutBasis (engine : Paper2.LeastCutEngine) {n : Nat} (root : Fin n)
    (es : Graph n) : LRT.CutBasis (Fin n) (Fin (fullTree engine root es).edges.length) where
  order := LRT.InputOrder.natural _
  root := root
  left := fun i => (fullTree engine root es).edges[i].left
  right := fun i => (fullTree engine root es).edges[i].right
  shore := fun i v => xor ((fullTree engine root es).edges[i].shore v)
    ((fullTree engine root es).edges[i].shore root)
  expansion := by
    intro U v
    have h := (full_tree_certificate engine root es).1.expand U v root
    rw [full_tree_projection, full_tree_projection] at h
    have hb := congrArg LRT.bit h
    rw [LRT.bit_xor, bit_expansion] at hb
    exact hb

theorem normalized_cut_value {n : Nat} (es : Graph n) (U : Shore n) (root : Fin n) :
    cutValue es (fun v => xor (U v) (U root)) = cutValue es U := by
  cases hr : U root with
  | false => simp
  | true =>
    have h := cut_value_symmetric es U
    change cutValue es (Paper2.GR.complement U) = cutValue es U at h
    simp only [Bool.xor_true]
    exact h

/-- Every actual basis shore minimizes capacity among the cuts separating its
stored endpoint pair, regardless of its root-out orientation. -/
theorem full_cut_basis_minimum (engine : Paper2.LeastCutEngine) {n : Nat}
    (root : Fin n) (es : Graph n)
    (i : Fin (fullTree engine root es).edges.length) (U : Shore n)
    (hU : xor (U ((fullCutBasis engine root es).left i))
      (U ((fullCutBasis engine root es).right i)) = true) :
    Cut.capacity es ((fullCutBasis engine root es).shore i) ≤ Cut.capacity es U := by
  let e := (fullTree engine root es).edges[i]
  have he : e ∈ (fullTree engine root es).edges := List.getElem_mem _
  have hm := (full_tree_certificate engine root es).2.1 e he
  have hc : U e.left ≠ U e.right := (xor_true_iff_ne _ _).mp hU
  have hle := minimum_cut_compare_separating (cut_value_symmetric es) hm U hc
  have hn : cutValue es ((fullCutBasis engine root es).shore i) = cutValue es e.shore :=
    normalized_cut_value es e.shore root
  rw [← hn] at hle
  unfold cutValue at hle
  exact_mod_cast hle

/-- Genuine cut-tree and exact N-1-query certificate, ready for LRT's scan. -/
theorem full_cut_basis_certificate (engine : Paper2.LeastCutEngine) {n : Nat}
    (root : Fin n) (es : Graph n) :
    (fullTree engine root es).calls = n - 1 ∧
    (fullTree engine root es).edges.length = n - 1 ∧
    (∀ i : Fin (fullTree engine root es).edges.length, ∀ U : Shore n,
      xor (U ((fullCutBasis engine root es).left i))
        (U ((fullCutBasis engine root es).right i)) = true →
      Cut.capacity es ((fullCutBasis engine root es).shore i) ≤ Cut.capacity es U) := by
  exact ⟨full_tree_call_count engine root es, full_tree_edge_count engine root es,
    full_cut_basis_minimum engine root es⟩

end Paper2Math.GomoryHu
