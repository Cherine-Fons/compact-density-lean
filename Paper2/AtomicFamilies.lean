import Paper2.BranchTransformations

/-!
Atomic parity families with forced membership. Lists of forced vertices have
set semantics: duplicates do not affect a family or its forced-terminal count.
-/

namespace Paper2

/-- Actual number of terminals in a shore, counted once per input vertex. -/
def terminalCount {n : Nat} (T U : Shore n) : Nat :=
  ((selectedVertices U).filter T).length

/-- The Boolean shore corresponding to the set represented by a vertex list. -/
def listShore {n : Nat} (vs : List (Fin n)) : Shore n := fun v => decide (v ∈ vs)

/-- The manuscript's atomic family; `odd=false` requests even parity. -/
def AtomicFamily {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (U : Shore n) : Prop :=
  (∀ v ∈ I, U v = true) ∧ (∀ v ∈ O, U v = false) ∧
    terminalCount T U % 2 = (if odd then 1 else 0)

structure AtomicDescriptor (n : Nat) where
  terminals : Shore n
  odd : Bool
  inside : List (Fin n)
  outside : List (Fin n)

def AtomicDescriptor.Accepts {n : Nat} (F : AtomicDescriptor n) (U : Shore n) : Prop :=
  AtomicFamily F.terminals F.odd F.inside F.outside U

/-- A conflicting forced-inside/forced-outside vertex makes the family empty. -/
theorem atomic_conflict_empty {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (v : Fin n) (hi : v ∈ I) (ho : v ∈ O) :
    ¬ ∃ U, AtomicFamily T odd I O U := by
  rintro ⟨U, hU⟩
  have ht := hU.1 v hi
  have hf := hU.2.1 v ho
  simp [ht] at hf

/-- Weighted cardinality modulo two is exactly the parity of the weight sum. -/
theorem odd_weight_count_parity {α : Type} (vs : List α) (w : α → Nat) :
    ((vs.filter (fun v => decide (w v % 2 = 1))).length) % 2 =
      (vs.map w).sum % 2 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    by_cases hv : w v % 2 = 1
    · simp only [List.filter_cons, hv, decide_true, ite_true, List.length_cons,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, hv, decide_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons]
      have hm := Nat.mod_lt (w v) (by decide : 0 < 2)
      omega

private theorem sum_map_add_atomic {α : Type} (vs : List α) (f g : α → Nat) :
    (vs.map (fun v => f v + g v)).sum = (vs.map f).sum + (vs.map g).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

def capacityTerminals {n : Nat} (G : CompactInstance n) : Shore n :=
  fun v => decide (G.capacity v % 2 = 1)

def plusTerminals {n : Nat} (G : CompactInstance n) : Shore n :=
  fun v => decide ((G.capacity v + vertexDegree G.support v) % 2 = 1)

/-- The manuscript's identity s ≡ |U ∩ T_f| (mod 2). -/
theorem capacity_terminal_parity {n : Nat} (G : CompactInstance n) (U : Shore n) :
    (terminalCount (capacityTerminals G) U : Int) % 2 = branchS G U % 2 := by
  have h := odd_weight_count_parity (selectedVertices U) G.capacity
  change (((selectedVertices U).filter (fun v => decide (G.capacity v % 2 = 1))).length : Int) % 2 =
    ((selectedVertices U).map G.capacity).sum % 2
  omega

/-- The manuscript's identity s+b ≡ |U ∩ T_+| (mod 2). -/
theorem plus_terminal_parity {n : Nat} (G : CompactInstance n) (U : Shore n) :
    (terminalCount (plusTerminals G) U : Int) % 2 =
      (branchS G U + branchB G U) % 2 := by
  have h := odd_weight_count_parity (selectedVertices U)
    (fun v => G.capacity v + vertexDegree G.support v)
  rw [sum_map_add_atomic] at h
  have hd := shore_degree_identity G.support U
  change (((selectedVertices U).filter (fun v => decide ((G.capacity v +
    vertexDegree G.support v) % 2 = 1))).length : Int) % 2 =
      ((shoreCapacity G U : Int) + (boundaryMultiplicity G.support U : Int)) % 2
  simp only [shoreCapacity, shoreDegreeSum] at *
  omega

/-- D0 is one atomic odd-parity family, without any forced vertices. -/
theorem low0_atomic_decomposition {n : Nat} (G : CompactInstance n) (U : Shore n) :
    BranchDomain G .low0 U ↔ AtomicFamily (plusTerminals G) true [] [] U := by
  have h := plus_terminal_parity G U
  simp only [BranchDomain, AtomicFamily, List.not_mem_nil, false_implies,
    implies_true, ite_true, true_and]
  omega

end Paper2
