import Paper2.OracleScalarCost
import Paper2.UnitWitnessCost

/-!
One-time materialization of a returned counted shore into indexed Boolean storage.

The pass calls the source membership routine once for each supplied vertex,
stores that Boolean in a real `Vector Bool n`, and returns the stored vector.
Subsequent membership is an indexed read of this vector.  It does not invoke the
old shore routine, nor is an arbitrary predicate declared to be a one-cost read.

The unit-cost RAM conventions are those of `UnitWitnessCost`: the canonical
vertex iterator is supplied as `List.finRange n`; initialization charges one
write and one loop test per cell plus the final loop test.  Each materialization
pass entry charges one loop inspection, the complete source-read charge, and one
indexed write; termination and final result construction are also charged.  The
proof/cost counters are ghost bookkeeping.  These are RAM bounds, not native Lean
runtime bounds or bounds for a parser/serializer.
-/

namespace Paper2
namespace StoredShoreCost

open UnitCost OracleRAM

/-- Read a cell of the stored characteristic vector. -/
def read {n : Nat} (table : Vector Bool n) (v : Fin n) : Bool := table[v.val]

/-- Every returned query reads the actual stored vector. -/
def query {n : Nat} (table : Vector Bool n) : CountedShore n := fun v => (read table v, 1)

@[simp] theorem query_value {n : Nat} (table : Vector Bool n) (v : Fin n) :
    (query table v).1 = read table v := rfl

@[simp] theorem query_operations {n : Nat} (table : Vector Bool n) (v : Fin n) :
    (query table v).2 = 1 := rfl

@[simp] theorem query_shore_value {n : Nat} (table : Vector Bool n) :
    shoreValue (query table) = read table := rfl

theorem query_read_bound {n : Nat} (table : Vector Bool n) :
    ∀ v, (query table v).2 ≤ 1 := by intro v; exact Nat.le_refl 1

@[simp] theorem read_set {n : Nat} (table : Vector Bool n) (u v : Fin n) (b : Bool) :
    read (table.set u.val b) v = if v = u then b else read table v := by
  by_cases h : v = u
  · subst v; simp [read]
  · have hval : u.val ≠ v.val := by intro he; exact h (Fin.ext he.symm)
    simp [read, Vector.getElem_set_ne, hval, h]

/-- Traverse the supplied vertex list once, retaining each returned bit. -/
def pass {n : Nat} (U : CountedShore n) :
    List (Fin n) → Vector Bool n → Counted (Vector Bool n)
  | [], table => ⟨table, 1⟩
  | v :: vs, table =>
      let answer := U v
      let written := step (table.set v.val answer.1)
      let rest := pass U vs written.value
      ⟨rest.value, 1 + answer.2 + written.operations + rest.operations⟩

/-- All visited cells retain the source value; all other cells are unchanged. -/
theorem pass_value {n : Nat} (U : CountedShore n) (vs : List (Fin n))
    (table : Vector Bool n) (v : Fin n) :
    read (pass U vs table).value v =
      if v ∈ vs then shoreValue U v else read table v := by
  induction vs generalizing table with
  | nil => simp [pass]
  | cons u us ih =>
      simp only [pass, step]
      rw [ih, read_set]
      by_cases hv : v ∈ us <;> by_cases hu : v = u <;>
        simp [hv, hu, shoreValue]

/-- Exact cost: one source call and two extra primitives per listed vertex. -/
theorem pass_operations {n : Nat} (U : CountedShore n) (vs : List (Fin n))
    (table : Vector Bool n) :
    (pass U vs table).operations = (vs.map (fun v => (U v).2)).sum + 2 * vs.length + 1 := by
  induction vs generalizing table with
  | nil => simp [pass]
  | cons v vs ih => simp [pass, step, ih]; omega

theorem pass_operations_bound {n : Nat} (U : CountedShore n) (vs : List (Fin n))
    (table : Vector Bool n) (D : Nat) (hD : ∀ v, (U v).2 ≤ D) :
    (pass U vs table).operations ≤ vs.length * (D + 2) + 1 := by
  induction vs generalizing table with
  | nil => simp [pass]
  | cons v vs ih =>
      have hv := hD v
      have hr := ih (table.set v.val (U v).1)
      simp only [pass, step, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Initialization and the full source-read pass are explicitly charged. -/
def materialize {n : Nat} (U : CountedShore n) : Counted (Vector Bool n) :=
  let initial : Counted (Vector Bool n) := ⟨Vector.replicate n false, 2 * n + 1⟩
  let result := pass U (List.finRange n) initial.value
  ⟨result.value, initial.operations + result.operations + 1⟩

/-- The stored vector has exactly the original shore's membership at every cell. -/
@[simp] theorem materialize_value {n : Nat} (U : CountedShore n) (v : Fin n) :
    read (materialize U).value v = shoreValue U v := by
  simp [materialize, pass_value, List.mem_finRange]

@[simp] theorem materialize_query_value {n : Nat} (U : CountedShore n) :
    shoreValue (query (materialize U).value) = shoreValue U := by
  funext v
  exact materialize_value U v

/-- This exact sum records the cost of each source query once. -/
theorem materialize_operations_exact {n : Nat} (U : CountedShore n) :
    (materialize U).operations =
      ((List.finRange n).map (fun v => (U v).2)).sum + 4 * n + 3 := by
  simp [materialize, pass_operations]
  omega

/-- A uniform read bound yields the one-time materialization budget. -/
def materializationBudget (n D : Nat) : Nat := n * (D + 4) + 3

theorem materialize_operations {n : Nat} (U : CountedShore n) (D : Nat)
    (hD : ∀ v, (U v).2 ≤ D) :
    (materialize U).operations ≤ materializationBudget n D := by
  have h := pass_operations_bound U (List.finRange n) (Vector.replicate n false) D hD
  simp only [List.length_finRange] at h
  simp only [materialize, materializationBudget, Nat.mul_add] at h ⊢
  omega

/-- The source-call iterator contains each vertex exactly once. -/
theorem source_query_once {n : Nat} (v : Fin n) :
    (List.finRange n).count v = 1 :=
  (List.nodup_finRange n).count_of_mem (List.mem_finRange v)

/-- The stored payload has exactly one Boolean cell per original vertex. -/
@[simp] theorem materialize_storage {n : Nat} (U : CountedShore n) :
    (materialize U).value.toArray.size = n := by simp

/-- Every lookup/write index in the pass is an original valid vertex index. -/
theorem source_index_bound {n : Nat} (v : Fin n) : v.val < n := v.isLt

/-- At a prefix of the supplied iterator the number processed and remaining are
bounded by n; hence materialization introduces no magnitude-dependent counter. -/
theorem pass_control_bounds {n : Nat} (processed remaining : List (Fin n))
    (h : List.finRange n = processed ++ remaining) :
    processed.length ≤ n ∧ remaining.length ≤ n := by
  have he := congrArg List.length h
  simp only [List.length_finRange, List.length_append] at he
  omega

end StoredShoreCost
end Paper2
