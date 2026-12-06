import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Paper2.FractionalColoring

/-!
A finite-type presentation of the exact distinguishable copy universe already
used by the compact manuscript model. These are representation theorems; no
execution algorithm expands the copies.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math
open Paper2

instance unitCopyDecidableEq (qs : List Nat) : DecidableEq (UnitCopy qs) := Classical.decEq _
instance unitCopyFintype (qs : List Nat) : Fintype (UnitCopy qs) :=
  Fintype.ofList (allUnitCopies qs) mem_all_unit_copies

theorem all_unit_copies_toFinset (qs : List Nat) :
    (allUnitCopies qs).toFinset = Finset.univ := by
  ext c
  simp [mem_all_unit_copies]

theorem card_unitCopy (qs : List Nat) : Fintype.card (UnitCopy qs) = qs.sum := by
  rw [Fintype.card, ← all_unit_copies_toFinset]
  rw [List.toFinset_card_of_nodup (all_unit_copies_nodup qs), all_unit_copies_length]

theorem sum_all_unit_copies {A : Type*} [AddCommMonoid A] (qs : List Nat)
    (f : UnitCopy qs → A) : ((allUnitCopies qs).map f).sum = ∑ c, f c := by
  rw [← all_unit_copies_toFinset qs]
  exact (List.sum_toFinset f (all_unit_copies_nodup qs)).symm

theorem copy_set_card {n : Nat} (es : List (SupportEdge n)) (S : GraphCopySelection es) :
    (Finset.univ.filter fun c => S c = true).card = copySetSize es S := by
  have hset : (Finset.univ.filter fun c => S c = true) =
      ((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).toFinset := by
    ext c
    simp [mem_all_unit_copies]
  rw [hset, List.toFinset_card_of_nodup ((all_unit_copies_nodup _).filter S)]
  rfl

theorem sum_copy_filter {n : Nat} {A : Type*} [AddCommMonoid A]
    (es : List (SupportEdge n)) (S : GraphCopySelection es) (f : GraphCopy es → A) :
    (((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).map f).sum =
      ∑ c, if S c then f c else 0 := by
  have h : (((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).map f).sum =
      ((allUnitCopies (es.map SupportEdge.multiplicity)).map
        (fun c => if S c then f c else 0)).sum := by
    induction allUnitCopies (es.map SupportEdge.multiplicity) with
    | nil => simp
    | cons c cs ih =>
      cases hS : S c <;> simp [hS,ih]
  rw [h, sum_all_unit_copies]

end Paper2Math
