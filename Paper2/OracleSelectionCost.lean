import Paper2.OracleScalarCost

/-! Instrumented finite filtering, integer selection, cut scoring and parity
tests. Their returned values refine the existing executable oracle operations. -/

namespace Paper2
namespace OracleRAM

def mapCounted (f : α → β × Nat) : List α → List β × Nat
  | [] => ([], 1)
  | a :: as =>
    let current := f a
    let rest := mapCounted f as
    (current.1::rest.1, current.2+rest.2+3)

theorem map_counted_value (f : α → β × Nat) (xs : List α) :
    (mapCounted f xs).1 = xs.map (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [mapCounted, ih]

theorem map_counted_bound (f : α → β × Nat) (xs : List α) (B : Nat)
    (hB : ∀ a ∈ xs, (f a).2 ≤ B) :
    (mapCounted f xs).2 ≤ xs.length*(B+3)+1 := by
  induction xs with
  | nil => simp [mapCounted]
  | cons a as ih =>
    have ha := hB a List.mem_cons_self
    have ht := ih (fun b hb => hB b (List.mem_cons_of_mem a hb))
    simp only [mapCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def filterMapCounted (f : α → Option β × Nat) : List α → List β × Nat
  | [] => ([], 1)
  | a :: as =>
    let call := f a
    let rest := filterMapCounted f as
    match call.1 with
    | none => (rest.1, call.2+rest.2+3)
    | some b => (b::rest.1, call.2+rest.2+4)

theorem filter_map_counted_value (f : α → Option β × Nat) (xs : List α) :
    (filterMapCounted f xs).1 = xs.filterMap (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : (f a).1 <;> simp [filterMapCounted, h, ih]

theorem filter_map_counted_bound (f : α → Option β × Nat) (xs : List α) (B : Nat)
    (hB : ∀ a ∈ xs, (f a).2 ≤ B) :
    (filterMapCounted f xs).2 ≤ xs.length*(B+4)+1 := by
  induction xs with
  | nil => simp [filterMapCounted]
  | cons a as ih =>
    have ha := hB a List.mem_cons_self
    have ht := ih (fun b hb => hB b (List.mem_cons_of_mem a hb))
    cases h : (f a).1 <;> simp only [filterMapCounted, h, List.length_cons,
      Nat.add_mul, Nat.one_mul] <;> omega

theorem filter_map_counted_charge (f : α → Option β × Nat) (xs : List α) :
    (filterMapCounted f xs).2 ≤ (xs.map (fun a => (f a).2)).sum+4*xs.length+1 := by
  induction xs with
  | nil => simp [filterMapCounted]
  | cons a as ih =>
    cases h : (f a).1 <;> simp only [filterMapCounted, h, List.length_cons,
      List.map_cons, List.sum_cons] <;> omega

def filterCounted (p : α → Bool × Nat) : List α → List α × Nat
  | [] => ([], 1)
  | a :: as =>
    let test := p a
    let rest := filterCounted p as
    if test.1 then (a::rest.1, test.2+rest.2+4)
    else (rest.1, test.2+rest.2+3)

theorem filter_counted_value (p : α → Bool × Nat) (xs : List α) :
    (filterCounted p xs).1 = xs.filter (fun a => (p a).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases h : (p a).1 <;> simp [filterCounted, h, ih]

theorem filter_counted_bound (p : α → Bool × Nat) (xs : List α) (B : Nat)
    (hB : ∀ a ∈ xs, (p a).2 ≤ B) :
    (filterCounted p xs).2 ≤ xs.length*(B+4)+1 := by
  induction xs with
  | nil => simp [filterCounted]
  | cons a as ih =>
    have ha := hB a List.mem_cons_self
    have ht := ih (fun b hb => hB b (List.mem_cons_of_mem a hb))
    cases h : (p a).1 <;> simp only [filterCounted, h, Bool.false_eq_true,
      ite_true, ite_false, List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

def minimumCounted (score : α → Int × Nat) : List α → Option α × Nat
  | [] => (none, 1)
  | a :: as =>
    let rest := minimumCounted score as
    match rest.1 with
    | none => (some a, rest.2+3)
    | some b =>
      let sa := score a
      let sb := score b
      (if sa.1 ≤ sb.1 then some a else some b, rest.2+sa.2+sb.2+4)

theorem minimum_counted_value (score : α → Int × Nat) (xs : List α) :
    (minimumCounted score xs).1 = integerMinimum (fun a => (score a).1) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : (minimumCounted score as).1 with
    | none => simp [minimumCounted, integerMinimum, ← ih, h]
    | some b => simp [minimumCounted, integerMinimum, ← ih, h]

theorem minimum_counted_bound (score : α → Int × Nat) (xs : List α) (B : Nat)
    (hB : ∀ a ∈ xs, (score a).2 ≤ B) :
    (minimumCounted score xs).2 ≤ xs.length*(2*B+4)+1 := by
  induction xs with
  | nil => simp [minimumCounted]
  | cons a as ih =>
    have ha := hB a List.mem_cons_self
    have ht := ih (fun b hb => hB b (List.mem_cons_of_mem a hb))
    cases h : (minimumCounted score as).1 with
    | none =>
      simp only [minimumCounted, h, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    | some b =>
      have hbmem := integer_minimum_mem (fun a => (score a).1) as b
        ((minimum_counted_value score as).symm.trans h)
      have hb := hB b (List.mem_cons_of_mem a hbmem)
      simp only [minimumCounted, h, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem integer_minimum_map (g : α → β) (score : β → Int) (xs : List α) :
    (integerMinimum (fun a => score (g a)) xs).map g = integerMinimum score (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : integerMinimum (fun a => score (g a)) as with
    | none => simp [integerMinimum, ← ih, h]
    | some b =>
      simp only [integerMinimum, List.map_cons, ← ih, h, Option.map_some]
      split <;> rfl

theorem gr_integer_argmin_eq (score : α → Int) (xs : List α) :
    GR.integerArgmin score xs = integerMinimum score xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [GR.integerArgmin, integerMinimum, ih]; rfl

def cutCounted {n : Nat} (U : CountedShore n) : List (Cut.Edge (Fin n)) → Nat × Nat
  | [] => (0, 1)
  | e :: es =>
    let a := U e.left
    let b := U e.right
    let rest := cutCounted U es
    ((if xor a.1 b.1 then e.capacity else 0)+rest.1, a.2+b.2+rest.2+8)

theorem cut_counted_value {n : Nat} (U : CountedShore n) (es : List (Cut.Edge (Fin n))) :
    (cutCounted U es).1 = Cut.capacity es (shoreValue U) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [cutCounted, Cut.capacity, Cut.edgeValue, Cut.crosses, shoreValue, ih]

theorem cut_counted_bound {n : Nat} (U : CountedShore n) (es : List (Cut.Edge (Fin n)))
    (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (cutCounted U es).2 ≤ es.length*(2*D+8)+1 := by
  induction es with
  | nil => simp [cutCounted]
  | cons e es ih =>
    have hl := hU e.left
    have hr := hU e.right
    simp only [cutCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def terminalIntersectionCounted {n : Nat} (T U : CountedShore n) : List (Fin n) → Nat × Nat
  | [] => (0, 1)
  | v :: vs =>
    let t := T v
    let u := U v
    let rest := terminalIntersectionCounted T U vs
    ((if t.1 && u.1 then 1 else 0)+rest.1, t.2+u.2+rest.2+6)

theorem terminal_intersection_counted_value {n : Nat} (T U : CountedShore n)
    (vs : List (Fin n)) :
    (terminalIntersectionCounted T U vs).1 = ((vs.filter (shoreValue U)).filter (shoreValue T)).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases ht : (T v).1 <;> cases hu : (U v).1 <;>
      simp [terminalIntersectionCounted, shoreValue, ht, hu, ih] <;> omega

theorem terminal_intersection_counted_bound {n : Nat} (T U : CountedShore n)
    (vs : List (Fin n)) (D K : Nat)
    (hT : ∀ v, (T v).2 ≤ K) (hU : ∀ v, (U v).2 ≤ D) :
    (terminalIntersectionCounted T U vs).2 ≤ vs.length*(K+D+6)+1 := by
  induction vs with
  | nil => simp [terminalIntersectionCounted]
  | cons v vs ih =>
    have ht := hT v
    have hu := hU v
    simp only [terminalIntersectionCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def parityTestCounted {n : Nat} (T U : CountedShore n) (odd : Bool) : Bool × Nat :=
  let count := terminalIntersectionCounted T U (List.finRange n)
  (decide (count.1%2 = 1) == odd, count.2+2*n+5)

theorem parity_test_counted_value {n : Nat} (T U : CountedShore n) (odd : Bool) :
    (parityTestCounted T U odd).1 = (GR.terminalParity (shoreValue T) (shoreValue U) == odd) := by
  simp [parityTestCounted, terminal_intersection_counted_value,
    GR.terminalParity, terminalCount, selectedVertices]

theorem parity_test_counted_bound {n : Nat} (T U : CountedShore n) (odd : Bool)
    (D K : Nat) (hT : ∀ v, (T v).2 ≤ K) (hU : ∀ v, (U v).2 ≤ D) :
    (parityTestCounted T U odd).2 ≤ n*(K+D+8)+6 := by
  have h := terminal_intersection_counted_bound T U (List.finRange n) D K hT hU
  simp only [List.length_finRange] at h
  simp only [parityTestCounted]
  simp only [Nat.mul_add] at *
  omega

end OracleRAM
end Paper2
