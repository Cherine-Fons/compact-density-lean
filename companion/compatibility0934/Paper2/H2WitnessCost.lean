import Paper2.H2Witness
import Paper2.UnitWitnessCost

/-!
Primitive-operation H2 scan and reconstruction in the same explicit RAM model
as UnitWitnessCost. Vertex capacity/cached-degree reads, scalar tests, allocation
arithmetic, loop checks and output cons cells are charged. Integer/natural views
are charged conservatively here. The singleton shore is a constant-size plan.
Cached degree construction is supplied by the existing degree-cache module.
-/

namespace Paper2
namespace H2Cost

open UnitCost

def test {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) (v : Fin n) : Counted Bool :=
  let f := step (G.capacity v)
  let d := step (degrees v)
  let unit := step (decide (f.value = 1))
  let large := step (decide (2 ≤ d.value))
  let both := step (unit.value && large.value)
  ⟨both.value, f.operations + d.operations + unit.operations + large.operations + both.operations⟩

@[simp] theorem test_value {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) (v : Fin n) :
    (test G degrees v).value = h2VertexTest G degrees v := by
  simp [test, step, h2VertexTest]
  rfl

@[simp] theorem test_operations {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) (v : Fin n) :
    (test G degrees v).operations = 5 := rfl

def scan {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    List (Fin n) → Counted (Option (Fin n))
  | [] => ⟨none, 1⟩
  | v :: vs =>
      let ht := test G degrees v
      if ht.value then ⟨some v, 1 + ht.operations + 1⟩ else
        let rest := scan G degrees vs
        ⟨rest.value, 1 + ht.operations + 1 + rest.operations⟩

@[simp] theorem scan_value {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (vs : List (Fin n)) : (scan G degrees vs).value = vs.find? (h2VertexTest G degrees) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [scan, test_value]
    cases hp : h2VertexTest G degrees v <;> simp [List.find?, hp, ih]

theorem scan_operations {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (vs : List (Fin n)) : (scan G degrees vs).operations ≤ 7 * vs.length + 1 := by
  induction vs with
  | nil => simp [scan]
  | cons v vs ih =>
    simp only [scan, test_operations]
    split <;> simp only [List.length_cons] <;> omega

def toNatural : List Int → Counted (List Nat)
  | [] => ⟨[], 1⟩
  | q :: qs =>
      let entry := step q.toNat
      let rest := toNatural qs
      let output := step (entry.value :: rest.value)
      ⟨output.value, 1 + entry.operations + rest.operations + output.operations⟩

@[simp] theorem to_natural_value (qs : List Int) : (toNatural qs).value = qs.map Int.toNat := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [toNatural, step, ih]

@[simp] theorem to_natural_operations (qs : List Int) : (toNatural qs).operations = 3 * qs.length + 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [toNatural, step, ih]; omega

def toInteger : List Nat → Counted (List Int)
  | [] => ⟨[], 1⟩
  | y :: ys =>
      let rest := toInteger ys
      let output := step ((y : Int) :: rest.value)
      ⟨output.value, 1 + rest.operations + output.operations⟩

@[simp] theorem to_integer_value (ys : List Nat) :
    (toInteger ys).value = ys.map (fun y : Nat => (y : Int)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [toInteger, step, ih]

@[simp] theorem to_integer_operations (ys : List Nat) : (toInteger ys).operations = 2 * ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [toInteger, step, ih]; omega

def allocateNatural : List Nat → Nat → Counted (List Nat)
  | [], _ => ⟨[], 1⟩
  | q :: qs, t =>
      let picked := step (min q t)
      let remaining := step (t - picked.value)
      let rest := allocateNatural qs remaining.value
      let output := step (picked.value :: rest.value)
      ⟨output.value, 1 + picked.operations + remaining.operations + rest.operations + output.operations⟩

@[simp] theorem allocate_natural_value (qs : List Nat) (t : Nat) :
    (allocateNatural qs t).value = fillBoundaryCounts qs t := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp [allocateNatural, step, fillBoundaryCounts, ih]

@[simp] theorem allocate_natural_operations (qs : List Nat) (t : Nat) :
    (allocateNatural qs t).operations = 4 * qs.length + 1 := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp [allocateNatural, step, ih]; omega

theorem fill_boundary_counts_length (qs : List Nat) (t : Nat) :
    (fillBoundaryCounts qs t).length = qs.length := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp [fillBoundaryCounts, ih]

def allocate (qs : List Int) (t : Int) : Counted (List Int) :=
  let ns := toNatural qs
  let target := step t.toNat
  let ys := allocateNatural ns.value target.value
  let result := toInteger ys.value
  ⟨result.value, ns.operations + target.operations + ys.operations + result.operations⟩

@[simp] theorem allocate_value (qs : List Int) (t : Int) :
    (allocate qs t).value = fillIntegerBoundaryCounts qs t := by
  simp [allocate, step, fillIntegerBoundaryCounts]

theorem allocate_operations (qs : List Int) (t : Int) :
    (allocate qs t).operations = 9 * qs.length + 4 := by
  simp [allocate, step, fill_boundary_counts_length]
  omega

def counts {n : Nat} (G : CompactInstance n) (v : Fin n) : Counted (List Int) :=
  let data := UnitCost.boundary (.singleton v) G.support
  let result := allocate data.value.1 2
  ⟨result.value, data.operations + result.operations⟩

@[simp] theorem counts_value {n : Nat} (G : CompactInstance n) (v : Fin n) :
    (counts G v).value = h2BoundaryCounts G v := by
  simp [counts, h2BoundaryCounts, planShore]

theorem counts_operations {n : Nat} (G : CompactInstance n) (v : Fin n) :
    (counts G v).operations ≤ 19 * G.support.length + 5 := by
  have hb := UnitCost.boundary_operations_le (.singleton v) G.support
  have ha := allocate_operations (UnitCost.boundary (.singleton v) G.support).value.1 2
  have hl : (UnitCost.boundary (.singleton v) G.support).value.1.length ≤ G.support.length := by
    rw [UnitCost.boundary_value]
    simp only [graphIntegerCapacities, boundaryCapacities, List.length_map]
    exact List.length_filter_le _ _
  simp only [counts]
  omega

def witness {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) : Counted (Option (CompactPair n)) :=
  let found := scan G degrees (List.finRange n)
  match found.value with
  | none => ⟨none, found.operations + 1⟩
  | some v =>
      let ys := counts G v
      let output := step (some (singletonShore v, ys.value))
      ⟨output.value, found.operations + 1 + ys.operations + output.operations⟩

@[simp] theorem witness_value {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    (witness G degrees).value = h2WitnessFromDegrees G degrees := by
  unfold witness h2WitnessFromDegrees
  rw [find_h2_vertex_eq]
  simp only [scan_value]
  cases hv : (List.finRange n).find? (h2VertexTest G degrees) <;>
    simp [step]

theorem witness_operations {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    (witness G degrees).operations ≤ 7 * n + 19 * G.support.length + 8 := by
  have hs := scan_operations G degrees (List.finRange n)
  simp only [List.length_finRange] at hs
  unfold witness
  dsimp only
  cases hv : (scan G degrees (List.finRange n)).value with
  | none => dsimp only; omega
  | some v =>
    have hc := counts_operations G v
    simp only [step]
    omega

theorem witness_operations_linear {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    (witness G degrees).operations ≤ 40 * (n + G.support.length + 1) := by
  have h := witness_operations G degrees
  omega

theorem witness_correct {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (U : Shore n) (ys : List Int)
    (h : (witness G degrees).value = some (U, ys)) :
    H2Shore G U ∧ CompactAdmissible G U ys ∧ ys.sum = 2 ∧ compactPairDensity G U ys = 2 := by
  rw [witness_value] at h
  exact h2_witness_correct G degrees hd U ys h

theorem witness_none_iff {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) :
    (witness G degrees).value = none ↔ ¬ ∃ U, H2Shore G U := by
  rw [witness_value]
  exact h2_witness_none_iff G degrees hd

end H2Cost
end Paper2
