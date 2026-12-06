import Paper2.CachedUnitWitness

/-!
A costed compact unit-witness constructor in an explicit unit-cost RAM model.

The RAM inputs are the capacity and cached-degree tables, the ordered support
records, and the canonical vertex iterator denoted semantically by `List.finRange`.
Each table lookup, support-record field read, scalar addition/subtraction or
remainder, integer/index comparison, and Boolean connective used below costs one.
List-loop inspection costs one per visited entry and at termination; each explicit
conditional adds one branch charge. The concrete shore-plan tag selects one of
two membership routines, each performing one equality or comparison. Constant-
arity cons construction and the final result construction each cost one where
shown. Register assignment, register projections, constant-size tagged tuple/plan
bookkeeping, and natural-to-integer views are free. Additional explicit match
charges are harmless overcounts. Cost-counter arithmetic and erased proofs are
ghost bookkeeping, not instructions. The recurrence constants are specific to
these conventions.

The output shore is a constant-size singleton or first-three plan, interpreted as
a Boolean predicate; it is not a materialized n-bit characteristic vector. The
output crossing-count list is built explicitly, with one cell per crossing
support edge. The formal input iterator is not an invocation of a separately
costed Lean list-building algorithm. The model does not include conversion from
other input representations or construction of the cached degree table.

This is a RAM arithmetic/comparison upper bound, not a bound on Lean evaluation,
runtime, or bit operations. In particular, the model does not charge arithmetic by
operand bit length. Correct cached degrees are required for correctness, not for
the operation bound. No parallel copies are expanded.
-/

namespace Paper2
namespace UnitCost

structure Counted (α : Type) where
  value : α
  operations : Nat

/-- A single charged RAM primitive with its mathematical result. Every use below
is a scalar operation/read or a constant-arity output constructor, never an
opaque graph operation or traversal. -/
def step (value : α) : Counted α := ⟨value, 1⟩

inductive ShorePlan (n : Nat) where
  | singleton (vertex : Fin n)
  | firstThree

def planShore {n : Nat} : ShorePlan n → Shore n
  | .singleton v => singletonShore v
  | .firstThree => firstVerticesShore n 3

/-- One equality or one comparison, according to the concrete plan. -/
def membership {n : Nat} (plan : ShorePlan n) (v : Fin n) : Counted Bool :=
  match plan with
  | .singleton w => step (decide (v = w))
  | .firstThree => step (decide (v.val < 3))

@[simp] theorem membership_value {n : Nat} (plan : ShorePlan n) (v : Fin n) :
    (membership plan v).value = planShore plan v := by cases plan <;> rfl

@[simp] theorem membership_operations {n : Nat} (plan : ShorePlan n) (v : Fin n) :
    (membership plan v).operations = 1 := by cases plan <;> rfl

/-- The two conditional tests defining the lower endpoint, with branch charges. -/
def lower (s : Int) : Counted Int :=
  let parity := step (s % 2)
  let even := step (decide (parity.value = 0))
  if even.value then ⟨1, parity.operations + even.operations + 1⟩ else
    let unit := step (decide (s = 1))
    ⟨if unit.value then 2 else 0,
      parity.operations + even.operations + 1 + unit.operations + 1⟩

@[simp] theorem lower_value (s : Int) : (lower s).value = lowerEndpoint s := by
  by_cases h : s % 2 = 0 <;> simp [lower, step, lowerEndpoint, h]

theorem lower_operations_le (s : Int) : (lower s).operations ≤ 5 := by
  by_cases h : s % 2 = 0 <;> simp [lower, step, h]

/-- The singleton predicate with every primitive exposed and the repeated total shared. -/
def singletonTest {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (v : Fin n) : Counted Bool :=
  let s := step (G.capacity v)
  let b := step (degrees v)
  let x := lower (s.value : Int)
  let total := step ((s.value : Int) + x.value)
  let nonneg := step (decide (0 ≤ x.value))
  let bounded := step (decide (x.value ≤ (b.value : Int)))
  let parity := step (total.value % 2)
  let odd := step (decide (parity.value = 1))
  let large := step (decide (3 ≤ total.value))
  let last := step (odd.value && large.value)
  let middle := step (bounded.value && last.value)
  let result := step (nonneg.value && middle.value)
  ⟨result.value, s.operations + b.operations + x.operations + total.operations +
    nonneg.operations + bounded.operations + parity.operations + odd.operations +
    large.operations + last.operations + middle.operations + result.operations⟩

@[simp] theorem singleton_test_value {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (v : Fin n) :
    (singletonTest G degrees v).value = singletonSeedGoodFromDegrees G degrees v := by
  simp [singletonTest, step, singletonSeedGoodFromDegrees, lower_value]

theorem singleton_test_operations_le {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (v : Fin n) :
    (singletonTest G degrees v).operations ≤ 16 := by
  have h := lower_operations_le (G.capacity v : Int)
  simp only [singletonTest, step]
  omega

/-- Scan the supplied vertex order, charging loop/control and the success branch. -/
def scan {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    List (Fin n) → Counted (Option (Fin n))
  | [] => ⟨none, 1⟩
  | v :: vs =>
      let test := singletonTest G degrees v
      if test.value then ⟨some v, 1 + test.operations + 1⟩ else
        let rest := scan G degrees vs
        ⟨rest.value, 1 + test.operations + 1 + rest.operations⟩

@[simp] theorem scan_value {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (vs : List (Fin n)) :
    (scan G degrees vs).value = vs.find? (singletonSeedGoodFromDegrees G degrees) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [scan, singleton_test_value]
    cases hp : singletonSeedGoodFromDegrees G degrees v <;>
      simp [List.find?, hp, ih]

theorem scan_operations_le {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (vs : List (Fin n)) : (scan G degrees vs).operations ≤ 18 * vs.length + 1 := by
  induction vs with
  | nil => simp [scan]
  | cons v vs ih =>
    have ht := singleton_test_operations_le G degrees v
    simp only [scan]
    split <;> simp only [List.length_cons] <;> omega

/-- Read each multiplicity and add it once; one loop/control charge per record. -/
def sumQ {n : Nat} : List (SupportEdge n) → Counted Nat
  | [] => ⟨0, 1⟩
  | e :: es =>
      let q := step e.multiplicity
      let rest := sumQ es
      let total := step (q.value + rest.value)
      ⟨total.value, 1 + q.operations + rest.operations + total.operations⟩

@[simp] theorem sumQ_value {n : Nat} (es : List (SupportEdge n)) :
    (sumQ es).value = totalMultiplicity es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [sumQ, step, totalMultiplicity] at *; omega

theorem sumQ_operations {n : Nat} (es : List (SupportEdge n)) :
    (sumQ es).operations = 3 * es.length + 1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [sumQ, step, ih]; omega

/-- The costed initial plan using a cached-degree scan. -/
def initialPlan {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    Counted (Option (ShorePlan n)) :=
  let q := sumQ G.support
  let unit := step (decide (q.value = 1))
  if unit.value then ⟨none, q.operations + unit.operations + 1⟩ else
    let found := scan G degrees (List.finRange n)
    ⟨some (match found.value with | some v => .singleton v | none => .firstThree),
      q.operations + unit.operations + 1 + found.operations + 1⟩

@[simp] theorem initial_plan_value {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) :
    (initialPlan G degrees).value.map planShore = initialFeasibleShoreFromDegrees G degrees := by
  unfold initialFeasibleShoreFromDegrees initialFeasibleShoreFromDegreesWithVisits
  by_cases hQ : totalMultiplicity G.support = 1
  · simp [initialPlan, step, hQ]
  · simp only [initialPlan, step, sumQ_value, scan_value, hQ, decide_false, Bool.false_eq_true,
      ite_false]
    rw [find_first_with_visits_value]
    cases (List.finRange n).find? (singletonSeedGoodFromDegrees G degrees) <;> rfl

theorem initial_plan_operations_le {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) :
    (initialPlan G degrees).operations ≤ 18 * n + 3 * G.support.length + 5 := by
  have hs := scan_operations_le G degrees (List.finRange n)
  simp only [List.length_finRange] at hs
  have hq := sumQ_operations G.support
  by_cases hQ : totalMultiplicity G.support = 1 <;>
    simp only [initialPlan, step, sumQ_value, hQ, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- Sum capacities on the concrete shore with explicit tests, reads and additions. -/
def sumCapacity {n : Nat} (G : CompactInstance n) (plan : ShorePlan n) :
    List (Fin n) → Counted Nat
  | [] => ⟨0, 1⟩
  | v :: vs =>
      let member := membership plan v
      let rest := sumCapacity G plan vs
      if member.value then
        let f := step (G.capacity v)
        let total := step (f.value + rest.value)
        ⟨total.value, 1 + member.operations + rest.operations + 1 + f.operations + total.operations⟩
      else ⟨rest.value, 1 + member.operations + rest.operations + 1⟩

@[simp] theorem sum_capacity_value {n : Nat} (G : CompactInstance n) (plan : ShorePlan n)
    (vs : List (Fin n)) :
    (sumCapacity G plan vs).value = ((vs.filter (planShore plan)).map G.capacity).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [sumCapacity, membership_value]
    cases hp : planShore plan v <;> simp [hp, step, ih]

theorem sum_capacity_operations_le {n : Nat} (G : CompactInstance n) (plan : ShorePlan n)
    (vs : List (Fin n)) : (sumCapacity G plan vs).operations ≤ 5 * vs.length + 1 := by
  induction vs with
  | nil => simp [sumCapacity]
  | cons v vs ih =>
    simp only [sumCapacity, membership_operations, step]
    split <;> simp only [List.length_cons] <;> omega

/-- Fused boundary count-list construction and sum, with field reads and cell writes. -/
def boundary {n : Nat} (plan : ShorePlan n) :
    List (SupportEdge n) → Counted (List Int × Nat)
  | [] => ⟨([], 0), 1⟩
  | e :: es =>
      let u := step e.u
      let v := step e.v
      let left := membership plan u.value
      let right := membership plan v.value
      let crosses := step (xor left.value right.value)
      let rest := boundary plan es
      if crosses.value then
        let q := step e.multiplicity
        let total := step (q.value + rest.value.2)
        let output := step ((q.value : Int) :: rest.value.1)
        ⟨(output.value, total.value), 1 + u.operations + v.operations + left.operations +
          right.operations + crosses.operations + rest.operations + 1 + q.operations +
          total.operations + output.operations⟩
      else ⟨rest.value, 1 + u.operations + v.operations + left.operations + right.operations +
        crosses.operations + rest.operations + 1⟩

@[simp] theorem boundary_value {n : Nat} (plan : ShorePlan n) (es : List (SupportEdge n)) :
    (boundary plan es).value =
      (graphIntegerCapacities es (planShore plan), boundaryMultiplicity es (planShore plan)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [boundary, step, membership_value, ih]
    cases hu : planShore plan e.u <;> cases hv : planShore plan e.v <;>
      simp [hu, hv, graphIntegerCapacities, boundaryCapacities, boundaryEdges,
        boundaryMultiplicity, edgeBoundaryCount, edgeCrosses] at *

theorem boundary_operations_le {n : Nat} (plan : ShorePlan n) (es : List (SupportEdge n)) :
    (boundary plan es).operations ≤ 10 * es.length + 1 := by
  induction es with
  | nil => simp [boundary]
  | cons e es ih =>
    simp only [boundary, step, membership_operations]
    split <;> simp only [List.length_cons] <;> omega

/-- One list test, and if nonempty one decrement and one output-cell write. -/
def omitCounted (qs : List Int) : Counted (List Int) :=
  match qs with
  | [] => ⟨[], 1⟩
  | q :: rest =>
      let reduced := step (q - 1)
      let output := step (reduced.value :: rest)
      ⟨output.value, 1 + reduced.operations + output.operations⟩

@[simp] theorem omit_value (qs : List Int) : (omitCounted qs).value = omitFirstCopy qs := by
  cases qs <;> rfl

theorem omit_operations_le (qs : List Int) : (omitCounted qs).operations ≤ 3 := by
  cases qs <;> simp [omitCounted, step]

/-- A costed full-boundary or one-omission vector using fused support data. -/
def counts {n : Nat} (G : CompactInstance n) (plan : ShorePlan n) : Counted (List Int) :=
  let s := sumCapacity G plan (List.finRange n)
  let data := boundary plan G.support
  let total := step ((s.value : Int) + (data.value.2 : Int))
  let parity := step (total.value % 2)
  let odd := step (decide (parity.value = 1))
  if odd.value then
    ⟨data.value.1, s.operations + data.operations + total.operations + parity.operations + odd.operations + 1⟩
  else
    let reduced := omitCounted data.value.1
    ⟨reduced.value, s.operations + data.operations + total.operations + parity.operations + odd.operations + 1 + reduced.operations⟩

@[simp] theorem counts_value {n : Nat} (G : CompactInstance n) (plan : ShorePlan n) :
    (counts G plan).value = unitBoundaryCounts G (planShore plan) := by
  by_cases h : ((shoreCapacity G (planShore plan) : Int) +
      (boundaryMultiplicity G.support (planShore plan) : Int)) % 2 = 1 <;>
    simp_all [counts, step, unitBoundaryCounts, shoreCapacity, selectedVertices]

theorem counts_operations_le {n : Nat} (G : CompactInstance n) (plan : ShorePlan n) :
    (counts G plan).operations ≤ 5 * n + 10 * G.support.length + 9 := by
  have hs := sum_capacity_operations_le G plan (List.finRange n)
  simp only [List.length_finRange] at hs
  have hb := boundary_operations_le plan G.support
  have ho := omit_operations_le (boundary plan G.support).value.1
  by_cases h : (((sumCapacity G plan (List.finRange n)).value : Int) +
      ((boundary plan G.support).value.2 : Int)) % 2 = 1 <;>
    simp only [counts, step, h, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- The complete costed unit-witness constructor. -/
def witness {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    Counted (Option (CompactPair n)) :=
  let start := initialPlan G degrees
  match start.value with
  | none => ⟨none, start.operations + 1⟩
  | some plan =>
      let ys := counts G plan
      let output := step (some (planShore plan, ys.value))
      ⟨output.value, start.operations + 1 + ys.operations + output.operations⟩

/-- Exact functional refinement to the previously proved cached constructor. -/
theorem witness_value {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    (witness G degrees).value = initialUnitWitnessFromDegrees G degrees := by
  have hs := initial_plan_value G degrees
  unfold initialUnitWitnessFromDegrees initialUnitWitnessFromDegreesWithVisits
  change (witness G degrees).value = (initialFeasibleShoreFromDegrees G degrees).map _
  rw [← hs]
  unfold witness
  cases h : (initialPlan G degrees).value <;> simp [h, step, counts_value]

/-- A concrete linear primitive-operation bound, independent of integer magnitudes. -/
theorem witness_operations_le {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    (witness G degrees).operations ≤ 23 * n + 13 * G.support.length + 16 := by
  have hi := initial_plan_operations_le G degrees
  unfold witness
  dsimp only
  cases hp : (initialPlan G degrees).value with
  | none => dsimp only; omega
  | some plan =>
    have hc := counts_operations_le G plan
    simp only [step]
    omega

/-- Absolute-constant O(n+m) bound in the declared RAM primitive model. -/
theorem witness_operations_linear {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    (witness G degrees).operations ≤ 40 * (n + G.support.length + 1) := by
  have h := witness_operations_le G degrees
  omega

/-- Correctness of the costed successful result under a correct degree table. -/
theorem witness_correct {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (U : Shore n) (ys : List Int) (h : (witness G degrees).value = some (U, ys)) :
    CompactAdmissible G U ys ∧ (1 : Rat) ≤ compactPairDensity G U ys := by
  rw [witness_value] at h
  exact initial_unit_witness_from_degrees_correct G ha degrees hd U ys h

/-- The costed result reports emptiness exactly on the active empty family. -/
theorem witness_empty_iff {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v) :
    (witness G degrees).value = none ↔ ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [witness_value]
  exact initial_unit_witness_from_degrees_empty_iff G ha degrees hd

end UnitCost
end Paper2
