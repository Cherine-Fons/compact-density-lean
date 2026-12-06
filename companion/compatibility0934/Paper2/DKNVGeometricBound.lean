import Paper2.BoundedGeometricWeights

/-!
Complete strongly polynomial geometric-sum length bound. The proof uses the
explicit bounded-weight existence theorem, not a convergence/length oracle.
The pigeonhole route gives a harmless constant 9M inside the base-two logarithm.
-/
namespace Paper2
namespace DKNV

def geometricDimensionBound (M : Nat) : Nat := (M + 1) * ((9 * M).log2 + 1)

def twoStepDimensionBound (M : Nat) : Nat := 2 * geometricDimensionBound M

theorem last_value_mem (xs : List Rat) (hne : xs ≠ []) : lastValue xs ∈ xs := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a xs =>
    cases xs with
    | nil => simp [lastValue]
    | cons b bs => exact List.mem_cons_of_mem a (last_value_mem (b :: bs) (by simp))
termination_by xs.length

theorem ternary_norm_le_length (row : List Int) (hrow : ∀ z ∈ row, z.natAbs ≤ 1) :
    (row.map Int.natAbs).sum ≤ row.length := by
  induction row with
  | nil => simp
  | cons z zs ih =>
    have hz := hrow z List.mem_cons_self
    have ht := ih (fun v hv => hrow v (List.mem_cons_of_mem z hv))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Convert the actual pigeonhole power bound into an explicit logarithmic dimension bound. -/
theorem pigeonhole_power_implies_length_bound (M k : Nat) (hM : 0 < M)
    (hpower : 2 ^ k ≤ M * IntegerCollision.dependenceBound M) :
    k + 1 ≤ geometricDimensionBound M := by
  have hb : 6 * M + 3 ≤ 9 * M := by omega
  have hdep : IntegerCollision.dependenceBound M ≤ (9 * M) ^ M := Nat.pow_le_pow_left hb M
  have hpow := Nat.le_trans hpower (Nat.mul_le_mul_left M hdep)
  have hl : M ≤ 9 * M := by omega
  have hmul := Nat.mul_le_mul_right ((9 * M) ^ M) hl
  have hfirst : M * (9 * M) ^ M ≤ (9 * M) ^ (M + 1) := by
    simpa only [Nat.pow_succ, Nat.mul_comm (9 * M)] using hmul
  have hlast := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := 9 * M))
    (show M + 1 ≠ 0 by omega)
  rw [← Nat.pow_mul] at hlast
  have hp : 2 ^ k < 2 ^ (((9 * M).log2 + 1) * (M + 1)) :=
    Nat.lt_of_le_of_lt (Nat.le_trans hpow hfirst) hlast
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
  unfold geometricDimensionBound
  rw [Nat.mul_comm]
  omega

/--
The geometric ternary-sum lemma, fully proved for rational nonnegative weights.
All dimensions, positivity, and coordinate bounds are explicit hypotheses;
there is no small-weight, LP, determinant, or sequence-length premise.
-/
theorem geometric_sequence_length_bound (M : Nat) (hM : 0 < M)
    (ws : List Rat) (rows : List (List Int)) (hwlen : ws.length = M)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hrlen : ∀ row ∈ rows, row.length = M)
    (hrternary : ∀ row ∈ rows, ∀ z ∈ row, z.natAbs ≤ 1)
    (hpositive : ∀ row ∈ rows, 0 < ternaryDot ws row)
    (hchain : GeometricChain (dotValues ws rows)) :
    rows.length ≤ geometricDimensionBound M := by
  cases rows with
  | nil => simp
  | cons first rest =>
    have hrows : first :: rest ≠ [] := by simp
    have hlpos : 0 < lastValue (dotValues ws (first :: rest)) := by
      have hm := last_value_mem (dotValues ws (first :: rest)) (by simp [dotValues])
      obtain ⟨row, hrow, he⟩ := List.mem_map.mp hm
      rw [← he]
      exact hpositive row hrow
    obtain ⟨normalized, hnl, hn, hnc, hnf⟩ := normalized_geometric_weights_exist
      ws (first :: rest) hrows hw hchain hlpos
    obtain ⟨bounded, _, hb, hbc, hbf⟩ := bounded_normalized_weights_exist
      normalized (first :: rest) hrows (hnl.trans hwlen) hn hrlen hrternary hnc hnf
    have hnorm : (first.map Int.natAbs).sum ≤ M := by
      have h := ternary_norm_le_length first (hrternary first List.mem_cons_self)
      rw [hrlen first List.mem_cons_self] at h
      exact h
    have hpower := bounded_normalized_sequence_power_bound bounded first rest M
      (IntegerCollision.dependenceBound M) hb hnorm hbc hbf
    exact pigeonhole_power_implies_length_bound M rest.length hM hpower

theorem alternate_first_map {α β : Type} (f : α → β) (xs : List α) :
    alternateFirst (xs.map f) = (alternateFirst xs).map f := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, alternateFirst, alternate_first_map f bs]
termination_by xs.length

theorem alternate_second_map {α β : Type} (f : α → β) (xs : List α) :
    alternateSecond (xs.map f) = (alternateSecond xs).map f := by
  cases xs with
  | nil => rfl
  | cons a xs => exact alternate_first_map f xs

/-- Complete dimension-only bound for the selected potentials in an accelerated run. -/
theorem two_step_sequence_length_bound_full (M : Nat) (hM : 0 < M)
    (ws : List Rat) (rows : List (List Int)) (hwlen : ws.length = M)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hrlen : ∀ row ∈ rows, row.length = M)
    (hrternary : ∀ row ∈ rows, ∀ z ∈ row, z.natAbs ≤ 1)
    (hpositive : ∀ row ∈ rows, 0 < ternaryDot ws row)
    (hchain : TwoStepChain (dotValues ws rows)) :
    rows.length ≤ twoStepDimensionBound M := by
  have hgeos := alternating_geometric_chains (dotValues ws rows) hchain
  have hgeo₁ : GeometricChain (dotValues ws (alternateFirst rows)) := by
    simpa only [dotValues, alternate_first_map] using hgeos.1
  have hgeo₂ : GeometricChain (dotValues ws (alternateSecond rows)) := by
    simpa only [dotValues, alternate_second_map] using hgeos.2
  have h₁ := geometric_sequence_length_bound M hM ws (alternateFirst rows) hwlen hw
    (fun row hr => hrlen row (mem_alternate_first rows row hr))
    (fun row hr => hrternary row (mem_alternate_first rows row hr))
    (fun row hr => hpositive row (mem_alternate_first rows row hr)) hgeo₁
  have h₂ := geometric_sequence_length_bound M hM ws (alternateSecond rows) hwlen hw
    (fun row hr => hrlen row (mem_alternate_second rows row hr))
    (fun row hr => hrternary row (mem_alternate_second rows row hr))
    (fun row hr => hpositive row (mem_alternate_second rows row hr)) hgeo₂
  have he := alternating_lengths rows
  unfold twoStepDimensionBound
  omega

/-- Ternary-coordinate spelling of the same complete accelerated sequence bound. -/
theorem ternary_two_step_sequence_length_bound (M : Nat) (hM : 0 < M)
    (ws : List Rat) (rows : List (List Int)) (hwlen : ws.length = M)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hrlen : ∀ row ∈ rows, row.length = M)
    (hrternary : ∀ row ∈ rows, ∀ z ∈ row, z = -1 ∨ z = 0 ∨ z = 1)
    (hpositive : ∀ row ∈ rows, 0 < ternaryDot ws row)
    (hchain : TwoStepChain (dotValues ws rows)) :
    rows.length ≤ twoStepDimensionBound M := by
  apply two_step_sequence_length_bound_full M hM ws rows hwlen hw hrlen _ hpositive hchain
  intro row hr z hz
  rcases hrternary row hr z hz with rfl | rfl | rfl <;> decide

end DKNV
end Paper2
