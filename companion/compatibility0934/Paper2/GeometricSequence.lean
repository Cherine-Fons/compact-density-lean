import Paper2.DKNVTernaryPotential

/-!
Elementary quantitative parts of the geometric ternary-sum argument.
This file deliberately keeps the bounded normalized feasible weight vector as
an explicit premise. Its existence is the separate polyhedral/determinant step
of DKNV Appendix C.1, not a consequence of the halving lemmas alone.
-/

namespace Paper2
namespace DKNV

def GeometricChain : List Rat → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => 2 * b ≤ a ∧ GeometricChain (b :: xs)

def dotValues (ws : List Rat) (rows : List (List Int)) : List Rat :=
  rows.map (ternaryDot ws)

/-- Scaling all weights scales the exact dot product by the same scalar. -/
theorem ternary_dot_scale (ws : List Rat) (row : List Int) (r : Rat) :
    ternaryDot (ws.map (fun w => r * w)) row = r * ternaryDot ws row := by
  induction ws generalizing row with
  | nil => simp [ternaryDot]
  | cons w ws ih =>
    cases row with
    | nil => simp [ternaryDot]
    | cons z zs =>
      simp only [List.map_cons, ternaryDot, ih]
      grind

/-- Bounding absolute coordinates bounds every signed dot product from above. -/
theorem ternary_dot_upper_bound (ws : List Rat) (row : List Int) (B : Rat) (hB : 0 ≤ B)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ B) :
    ternaryDot ws row ≤ B * ((row.map Int.natAbs).sum : Rat) := by
  induction ws generalizing row with
  | nil =>
    exact Rat.mul_nonneg hB Rat.natCast_nonneg
  | cons w ws ih =>
    cases row with
    | nil => simp [ternaryDot]
    | cons z zs =>
      have hh := hw w (by simp)
      have ht := ih zs (fun v hv => hw v (by simp [hv]))
      have hz : (z : Rat) ≤ (z.natAbs : Rat) := by
        exact Rat.intCast_le_intCast.mpr Int.le_natAbs
      have hm := Rat.mul_le_mul_of_nonneg_left hz hh.1
      have hm' := Rat.mul_le_mul_of_nonneg_right hh.2 (Rat.natCast_nonneg (a := z.natAbs))
      simp only [ternaryDot, List.map_cons, List.sum_cons, Rat.natCast_add]
      grind

def lastValue : List Rat → Rat
  | [] => 0
  | [a] => a
  | _ :: b :: xs => lastValue (b :: xs)

/-- Repeated halving controls the exact endpoint ratio without logarithms. -/
theorem geometric_endpoint_bound (a : Rat) (xs : List Rat)
    (hchain : GeometricChain (a :: xs)) :
    (2 : Rat) ^ xs.length * lastValue (a :: xs) ≤ a := by
  induction xs generalizing a with
  | nil => simp [lastValue]
  | cons b xs ih =>
    have hh : 2 * b ≤ a := hchain.1
    have ht := ih b hchain.2
    have hm := Rat.mul_le_mul_of_nonneg_left ht (by decide : (0 : Rat) ≤ 2)
    simp only [List.length_cons, Rat.pow_succ, lastValue]
    grind

theorem geometric_chain_scale (xs : List Rat) (r : Rat) (hr : 0 ≤ r)
    (hchain : GeometricChain xs) : GeometricChain (xs.map (fun x => r * x)) := by
  induction xs with
  | nil => simp [GeometricChain]
  | cons a xs ih =>
    cases xs with
    | nil => simp [GeometricChain]
    | cons b bs =>
      have hm := Rat.mul_le_mul_of_nonneg_left hchain.1 hr
      have ht := ih hchain.2
      exact ⟨by grind, ht⟩

theorem last_value_map (xs : List Rat) (hne : xs ≠ []) (f : Rat → Rat) :
    lastValue (xs.map f) = f (lastValue xs) := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs => exact ih (by simp)

theorem dot_values_scale (ws : List Rat) (rows : List (List Int)) (r : Rat) :
    dotValues (ws.map (fun w => r * w)) rows = (dotValues ws rows).map (fun x => r * x) := by
  simp only [dotValues, List.map_map]
  apply List.map_congr_left
  intro row _
  exact ternary_dot_scale ws row r

/-- The geometric-sum linear system is feasible by normalizing the original weights. -/
theorem normalized_geometric_weights_exist (ws : List Rat) (rows : List (List Int))
    (hrows : rows ≠ []) (hnonneg : ∀ w ∈ ws, 0 ≤ w)
    (hchain : GeometricChain (dotValues ws rows))
    (hlast : 0 < lastValue (dotValues ws rows)) :
    ∃ ws', ws'.length = ws.length ∧ (∀ w ∈ ws', 0 ≤ w) ∧
      GeometricChain (dotValues ws' rows) ∧ lastValue (dotValues ws' rows) = 1 := by
  let r : Rat := 1 / lastValue (dotValues ws rows)
  have hr : 0 < r := by
    change 0 < 1 / lastValue (dotValues ws rows)
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr hlast
  refine ⟨ws.map (fun w => r * w), by simp, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact Rat.mul_nonneg (Rat.le_of_lt hr) (hnonneg v hv)
  · rw [dot_values_scale]
    exact geometric_chain_scale _ r (Rat.le_of_lt hr) hchain
  · rw [dot_values_scale, last_value_map]
    · exact Rat.div_mul_cancel (Rat.ne_of_gt hlast)
    · simpa [dotValues] using hrows

/--
Once the bounded normalized feasible weight vector is provided, the complete
power bound is elementary. The existence of such a bounded vector is not
assumed by any theorem advertised as a complete iteration bound.
-/
theorem bounded_normalized_sequence_power_bound (ws : List Rat)
    (first : List Int) (rest : List (List Int)) (M B : Nat)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ (B : Rat))
    (hfirst : (first.map Int.natAbs).sum ≤ M)
    (hchain : GeometricChain (dotValues ws (first :: rest)))
    (hlast : lastValue (dotValues ws (first :: rest)) = 1) :
    2 ^ rest.length ≤ M * B := by
  have he := geometric_endpoint_bound (ternaryDot ws first) (dotValues ws rest) hchain
  have hu := ternary_dot_upper_bound ws first B Rat.natCast_nonneg hw
  have hM : (((first.map Int.natAbs).sum : Nat) : Rat) ≤ (M : Rat) :=
    Rat.natCast_le_natCast.mpr hfirst
  have hm := Rat.mul_le_mul_of_nonneg_left hM (Rat.natCast_nonneg (a := B))
  have he' : ((2 ^ rest.length : Nat) : Rat) ≤ ((M * B : Nat) : Rat) := by
    simp only [dotValues, List.length_map] at he
    change ((2 : Rat) ^ rest.length) * lastValue (dotValues ws (first :: rest)) ≤ _ at he
    rw [hlast] at he
    simp only [Rat.natCast_mul, Rat.natCast_pow]
    grind
  exact Rat.natCast_le_natCast.mp he'

/-- Explicit logarithmic dimension bound used after the determinant estimate. -/
def geometricLengthBound (M : Nat) : Nat := (M + 1) * ((3 * M).log2 + 1)

theorem determinant_power_implies_length_bound (M k : Nat) (hM : 0 < M)
    (hpower : 2 ^ k ≤ M * (3 * M) ^ M) : k + 1 ≤ geometricLengthBound M := by
  have hl : M ≤ 3 * M := by omega
  have hmul := Nat.mul_le_mul_right ((3 * M) ^ M) hl
  have hfirst : M * (3 * M) ^ M ≤ (3 * M) ^ (M + 1) := by
    simpa only [Nat.pow_succ, Nat.mul_comm (3 * M)] using hmul
  have hlast := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := 3 * M))
    (show M + 1 ≠ 0 by omega)
  rw [← Nat.pow_mul] at hlast
  have hpow : 2 ^ k < 2 ^ (((3 * M).log2 + 1) * (M + 1)) :=
    Nat.lt_of_le_of_lt (Nat.le_trans hpower hfirst) hlast
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  unfold geometricLengthBound
  rw [Nat.mul_comm]
  omega

/-- The logarithmic sequence length follows from the bounded feasibility witness. -/
theorem bounded_normalized_sequence_length_bound (ws : List Rat)
    (first : List Int) (rest : List (List Int)) (M : Nat) (hM : 0 < M)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ (((3 * M) ^ M : Nat) : Rat))
    (hfirst : (first.map Int.natAbs).sum ≤ M)
    (hchain : GeometricChain (dotValues ws (first :: rest)))
    (hlast : lastValue (dotValues ws (first :: rest)) = 1) :
    (first :: rest).length ≤ geometricLengthBound M := by
  exact determinant_power_implies_length_bound M rest.length hM
    (bounded_normalized_sequence_power_bound ws first rest M ((3 * M) ^ M)
      hw hfirst hchain hlast)

/-- The exact two-step decrease relation before taking alternating subsequences. -/
def TwoStepChain : List Rat → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: xs => 2 * c ≤ a ∧ TwoStepChain (b :: c :: xs)

def alternateFirst {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: xs => a :: alternateFirst xs

def alternateSecond {α : Type} (xs : List α) : List α := alternateFirst xs.tail

theorem alternate_first_cons {α : Type} (a : α) (xs : List α) :
    alternateFirst (a :: xs) = a :: alternateSecond xs := by
  cases xs <;> rfl

theorem alternate_second_cons {α : Type} (a : α) (xs : List α) :
    alternateSecond (a :: xs) = alternateFirst xs := rfl

/-- The alternating subsequences partition the full list of iterates. -/
theorem alternating_lengths {α : Type} (xs : List α) :
    (alternateFirst xs).length + (alternateSecond xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [alternate_first_cons, alternate_second_cons]
    simp only [List.length_cons]
    omega

theorem two_step_chain_tail (xs : List Rat) (h : TwoStepChain xs) :
    TwoStepChain xs.tail := by
  cases xs with
  | nil => trivial
  | cons a xs =>
    cases xs with
    | nil => trivial
    | cons b xs =>
      cases xs with
      | nil => trivial
      | cons c cs => exact h.2

/-- Actual two-step halving yields ordinary geometric chains on both parity subsequences. -/
theorem alternating_geometric_chains (xs : List Rat) (h : TwoStepChain xs) :
    GeometricChain (alternateFirst xs) ∧ GeometricChain (alternateSecond xs) := by
  induction xs with
  | nil => exact ⟨True.intro, True.intro⟩
  | cons a xs ih =>
    have ht := ih (two_step_chain_tail (a :: xs) h)
    rw [alternate_second_cons]
    refine ⟨?_, ht.1⟩
    cases xs with
    | nil => trivial
    | cons b bs =>
      cases bs with
      | nil => trivial
      | cons c cs =>
        change GeometricChain (a :: alternateFirst (c :: cs))
        rw [alternate_first_cons]
        refine ⟨h.1, ?_⟩
        simpa only [alternate_second_cons, alternate_first_cons] using ht.2

theorem mem_alternate_first {α : Type} (xs : List α) (x : α)
    (hx : x ∈ alternateFirst xs) : x ∈ xs := by
  cases xs with
  | nil => simp [alternateFirst] at hx
  | cons a xs =>
    cases xs with
    | nil => simpa [alternateFirst] using hx
    | cons b bs =>
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · have ht := mem_alternate_first bs x hx
        simp [ht]
termination_by xs.length

theorem mem_alternate_second {α : Type} (xs : List α) (x : α)
    (hx : x ∈ alternateSecond xs) : x ∈ xs :=
  List.mem_of_mem_tail (mem_alternate_first xs.tail x hx)

/-- Combining the two logarithmic subsequence bounds counts every iterate once. -/
theorem two_step_sequence_length_bound (xs : List Rat) (K : Nat)
    (hfirst : (alternateFirst xs).length ≤ K)
    (hsecond : (alternateSecond xs).length ≤ K) : xs.length ≤ 2 * K := by
  have h := alternating_lengths xs
  omega

end DKNV
end Paper2
