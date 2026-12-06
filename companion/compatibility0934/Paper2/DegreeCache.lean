import Paper2.DegreeSums
import Paper2.UnitWitnessCost

/-!
A real fixed-size array degree cache, constructed by one support-record pass.
Each record adds its binary multiplicity at its two distinct endpoints. The
arithmetic count is independent of multiplicity magnitudes; no copies expand.
-/

namespace Paper2

def degreeRead (table : Vector Nat n) (v : Fin n) : Nat := table[v.val]

def degreeAdd (table : Vector Nat n) (v : Fin n) (q : Nat) : Vector Nat n :=
  table.set v.val (degreeRead table v + q)

theorem degree_read_add (table : Vector Nat n) (u v : Fin n) (q : Nat) :
    degreeRead (degreeAdd table u q) v = degreeRead table v + if v = u then q else 0 := by
  by_cases h : v = u
  · subst v; simp [degreeRead, degreeAdd]
  · have hv : u.val ≠ v.val := by intro he; exact h (Fin.ext he.symm)
    simp [degreeRead, degreeAdd, Vector.getElem_set_ne, hv, h]

def addSupportDegree (table : Vector Nat n) (e : SupportEdge n) : Vector Nat n :=
  degreeAdd (degreeAdd table e.u e.multiplicity) e.v e.multiplicity

theorem degree_read_support (table : Vector Nat n) (e : SupportEdge n) (v : Fin n) :
    degreeRead (addSupportDegree table e) v = degreeRead table v +
      (if e.u = v ∨ e.v = v then e.multiplicity else 0) := by
  rw [addSupportDegree, degree_read_add, degree_read_add]
  have hne := supportEdge_ne e
  by_cases hu : v = e.u <;> by_cases hv : v = e.v
  · exact False.elim (hne (hu.symm.trans hv))
  · subst v; simp_all
  · subst v; simp_all [eq_comm]
  · simp [hu, hv, Ne.symm hu, Ne.symm hv]

def accumulateDegrees : List (SupportEdge n) → Vector Nat n → Vector Nat n
  | [], table => table
  | e :: es, table => accumulateDegrees es (addSupportDegree table e)

/-- The actual array pass agrees at every cell with the semantic degree sum. -/
theorem degree_accumulation_correct (es : List (SupportEdge n)) (table : Vector Nat n) (v : Fin n) :
    degreeRead (accumulateDegrees es table) v = degreeRead table v + vertexDegree es v := by
  induction es generalizing table with
  | nil => simp [accumulateDegrees, vertexDegree]
  | cons e es ih =>
    rw [accumulateDegrees, ih, degree_read_support]
    simp only [vertexDegree, List.map_cons, List.sum_cons]
    omega

def degreeVector {n : Nat} (G : CompactInstance n) : Vector Nat n :=
  accumulateDegrees G.support (Vector.replicate n 0)

def cachedDegrees {n : Nat} (G : CompactInstance n) (v : Fin n) : Nat :=
  degreeRead (degreeVector G) v

theorem degree_vector_correct {n : Nat} (G : CompactInstance n) (v : Fin n) :
    degreeRead (degreeVector G) v = vertexDegree G.support v := by
  rw [degreeVector, degree_accumulation_correct]
  simp [degreeRead]

theorem cached_degrees_correct {n : Nat} (G : CompactInstance n) :
    ∀ v, cachedDegrees G v = vertexDegree G.support v := degree_vector_correct G

/-- A vertex degree is at most the total multiplicity, not the number of copies
materialized by any procedure. -/
theorem degree_cache_vertex_degree_le_total (es : List (SupportEdge n)) (v : Fin n) :
    vertexDegree es v ≤ totalMultiplicity es := by
  induction es with
  | nil => simp [vertexDegree, totalMultiplicity]
  | cons e es ih =>
    simp only [vertexDegree, totalMultiplicity, List.map_cons, List.sum_cons] at *
    split <;> omega

theorem degree_vector_bound {n : Nat} (G : CompactInstance n) (v : Fin n) :
    degreeRead (degreeVector G) v ≤ totalMultiplicity G.support := by
  rw [degree_vector_correct]
  exact degree_cache_vertex_degree_le_total G.support v

theorem degree_prefix_bound (es processed suffix : List (SupportEdge n)) (h : es = processed ++ suffix)
    (v : Fin n) :
    degreeRead (accumulateDegrees processed (Vector.replicate n 0)) v ≤ totalMultiplicity es := by
  rw [degree_accumulation_correct]
  have hv := degree_cache_vertex_degree_le_total processed v
  rw [h]
  simp only [totalMultiplicity, List.map_append, List.sum_append] at *
  simp only [degreeRead, Vector.getElem_replicate, Nat.zero_add]
  omega

/-- The primitive first-endpoint addition and its stored cell are bounded by 2Q
at every support-processed state of the actual pass. -/
theorem degree_first_add_intermediate_bound (processed suffix : List (SupportEdge n))
    (e : SupportEdge n) (v : Fin n) :
    degreeRead (degreeAdd (accumulateDegrees processed (Vector.replicate n 0)) e.u e.multiplicity) v ≤
      2 * totalMultiplicity (processed ++ e :: suffix) := by
  have hv := degree_prefix_bound (processed ++ e :: suffix) processed (e :: suffix) rfl v
  have he : e.multiplicity ≤ totalMultiplicity (processed ++ e :: suffix) := by
    simp [totalMultiplicity]
    omega
  rw [degree_read_add]
  split <;> omega

/-- The second endpoint is distinct, so its add reads the unmodified processed cell. -/
theorem degree_second_add_input (table : Vector Nat n) (e : SupportEdge n) :
    degreeRead (degreeAdd table e.u e.multiplicity) e.v = degreeRead table e.v := by
  rw [degree_read_add]
  simp [Ne.symm (supportEdge_ne e)]

namespace DegreeCost
open UnitCost

/-- Scalar reads, additions, indexed writes and the record-loop inspection are
all explicit charged primitives in the existing RAM model. -/
def pass : List (SupportEdge n) → Vector Nat n → Counted (Vector Nat n)
  | [], table => ⟨table, 1⟩
  | e :: es, table =>
      let u := step e.u
      let v := step e.v
      let q := step e.multiplicity
      let a := step (degreeRead table u.value)
      let b := step (a.value + q.value)
      let first := step (table.set u.value.val b.value)
      let c := step (degreeRead first.value v.value)
      let d := step (c.value + q.value)
      let second := step (first.value.set v.value.val d.value)
      let rest := pass es second.value
      ⟨rest.value, 1 + u.operations + v.operations + q.operations + a.operations + b.operations +
        first.operations + c.operations + d.operations + second.operations + rest.operations⟩

@[simp] theorem pass_value (es : List (SupportEdge n)) (table : Vector Nat n) :
    (pass es table).value = accumulateDegrees es table := by
  induction es generalizing table with
  | nil => rfl
  | cons e es ih => simp [pass, step, accumulateDegrees, addSupportDegree, degreeAdd, ih]

@[simp] theorem pass_operations (es : List (SupportEdge n)) (table : Vector Nat n) :
    (pass es table).operations = 10 * es.length + 1 := by
  induction es generalizing table with
  | nil => rfl
  | cons e es ih => simp [pass, step, ih]; omega

/-- Initialization charges n zero-cell writes and n+1 loop tests exactly once. -/
def build {n : Nat} (G : CompactInstance n) : Counted (Vector Nat n) :=
  let initial : Counted (Vector Nat n) := ⟨Vector.replicate n 0, 2*n+1⟩
  let result := pass G.support initial.value
  ⟨result.value, initial.operations + result.operations⟩

@[simp] theorem build_value {n : Nat} (G : CompactInstance n) : (build G).value = degreeVector G := by
  simp [build, degreeVector]

theorem build_operations {n : Nat} (G : CompactInstance n) :
    (build G).operations = 2*n + 10*G.support.length + 2 := by
  simp [build]
  omega

theorem build_operations_linear {n : Nat} (G : CompactInstance n) :
    (build G).operations ≤ 20 * (n + G.support.length + 1) := by
  rw [build_operations]
  omega

end DegreeCost
end Paper2
