import Paper2.FixedShoreTheorem

/-!
Unreduced integer output values and the semantic output contract.

`DensityFraction` stores the actual integer pair without a coprimality condition
or a normalization operation. Its rational interpretation is only semantic.
`DensityResult` describes candidate output data: its empty constructor returns
exactly (0, 1), reports emptiness, and has no witness. The separate predicate
`DensityResultCorrect` requires that this report is true, or that an attaining
admissible witness is globally optimal. No solver or complexity claim is made.
-/

namespace Paper2

open scoped Rat

/-- A nonnegative exact value stored as an unreduced integer pair. -/
structure DensityFraction where
  numerator : Int
  denominator : Int
  numerator_nonneg : 0 ≤ numerator
  denominator_pos : 0 < denominator

/-- Rational semantics; this is not an executable normalization requirement. -/
def densityFractionValue (value : DensityFraction) : Rat :=
  value.numerator /. value.denominator

/-- The exact pair returned when emptiness is reported. -/
def zeroDensityFraction : DensityFraction where
  numerator := 0
  denominator := 1
  numerator_nonneg := by omega
  denominator_pos := by omega

theorem zero_density_fraction_value : densityFractionValue zeroDensityFraction = 0 := by
  decide

/-- The displayed integer numerator is nonnegative for every admissible pair. -/
theorem admissible_numerator_nonneg {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (h : CompactAdmissible G U ys) :
    0 ≤ 2 * ((internalMultiplicity G.support U : Int) + ys.sum) := by
  have hy := (integer_bounds_sum_interval h.2.1).1
  omega

/-- The displayed integer denominator is positive on the admissible domain. -/
theorem admissible_denominator_pos {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (h : CompactAdmissible G U ys) :
    0 < (shoreCapacity G U : Int) + ys.sum - 1 := by
  have htotal := h.2.2.2
  omega

/-- Directly store the manuscript's integer numerator and denominator. -/
def fractionFromAdmissible {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (h : CompactAdmissible G U ys) : DensityFraction where
  numerator := 2 * ((internalMultiplicity G.support U : Int) + ys.sum)
  denominator := (shoreCapacity G U : Int) + ys.sum - 1
  numerator_nonneg := admissible_numerator_nonneg G U ys h
  denominator_pos := admissible_denominator_pos G U ys h

theorem fraction_from_admissible_numerator {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (h : CompactAdmissible G U ys) :
    (fractionFromAdmissible G U ys h).numerator =
      2 * ((internalMultiplicity G.support U : Int) + ys.sum) := by
  rfl

theorem fraction_from_admissible_denominator {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (h : CompactAdmissible G U ys) :
    (fractionFromAdmissible G U ys h).denominator =
      (shoreCapacity G U : Int) + ys.sum - 1 := by
  rfl

theorem fraction_from_admissible_value {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (h : CompactAdmissible G U ys) :
    densityFractionValue (fractionFromAdmissible G U ys h) = compactPairDensity G U ys := by
  rfl

/-- Candidate output data. The attaining constructor records feasibility and
equality to its witness ratio, but global optimality is a separate specification. -/
inductive DensityResult {n : Nat} (G : CompactInstance n) where
  | empty
  | attained (value : DensityFraction) (shore : Shore n) (counts : List Int)
      (admissible : CompactAdmissible G shore counts)
      (representsWitness : densityFractionValue value = compactPairDensity G shore counts)

def densityResultFraction {n : Nat} {G : CompactInstance n}
    (result : DensityResult G) : DensityFraction :=
  match result with
  | .empty => zeroDensityFraction
  | .attained value _ _ _ _ => value

def densityResultReportsEmpty {n : Nat} {G : CompactInstance n}
    (result : DensityResult G) : Bool :=
  match result with
  | .empty => true
  | .attained _ _ _ _ _ => false

def densityResultWitness {n : Nat} {G : CompactInstance n}
    (result : DensityResult G) : Option (Shore n × List Int) :=
  match result with
  | .empty => none
  | .attained _ U ys _ _ => some (U, ys)

/-- Truth of the emptiness report or global optimality of the supplied witness.
No global optimizer is postulated by this definition. -/
def DensityResultCorrect {n : Nat} {G : CompactInstance n}
    (result : DensityResult G) : Prop :=
  match result with
  | .empty => ∀ (U : Shore n) (ys : List Int), ¬ CompactAdmissible G U ys
  | .attained value _ _ _ _ =>
      ∀ (U : Shore n) (ys : List Int), CompactAdmissible G U ys →
        compactPairDensity G U ys ≤ densityFractionValue value

/-- A feasible witness determines a raw candidate output without any gcd step. -/
def resultFromAdmissible {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (h : CompactAdmissible G U ys) : DensityResult G :=
  .attained (fractionFromAdmissible G U ys h) U ys h
    (fraction_from_admissible_value G U ys h)

/-- The empty constructor returns the exact specified pair, flag, and absent witness.
This output-shape theorem does not assert that any particular instance is empty. -/
theorem density_result_empty_output {n : Nat} (G : CompactInstance n) :
    (densityResultFraction (DensityResult.empty (G := G))).numerator = 0 ∧
    (densityResultFraction (DensityResult.empty (G := G))).denominator = 1 ∧
    densityResultReportsEmpty (DensityResult.empty (G := G)) = true ∧
    densityResultWitness (DensityResult.empty (G := G)) = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem density_result_numerator_nonneg {n : Nat} {G : CompactInstance n}
    (result : DensityResult G) : 0 ≤ (densityResultFraction result).numerator :=
  (densityResultFraction result).numerator_nonneg

theorem density_result_denominator_pos {n : Nat} {G : CompactInstance n}
    (result : DensityResult G) : 0 < (densityResultFraction result).denominator :=
  (densityResultFraction result).denominator_pos

/-- Correctness of an empty result is exactly emptiness of the admissible family. -/
theorem density_result_empty_correct_iff {n : Nat} (G : CompactInstance n) :
    DensityResultCorrect (DensityResult.empty (G := G)) ↔
      ∀ (U : Shore n) (ys : List Int), ¬ CompactAdmissible G U ys := by
  rfl

/-- A candidate built from a witness is correct exactly when that witness is maximal. -/
theorem result_from_admissible_correct_iff {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (h : CompactAdmissible G U ys) :
    DensityResultCorrect (resultFromAdmissible G U ys h) ↔
      ∀ (V : Shore n) (zs : List Int), CompactAdmissible G V zs →
        compactPairDensity G V zs ≤ compactPairDensity G U ys := by
  rfl

/-- Every nonempty candidate contains an actual admissible witness for its value. -/
theorem density_result_nonempty_has_witness {n : Nat} {G : CompactInstance n}
    (result : DensityResult G) (h : densityResultReportsEmpty result = false) :
    ∃ (U : Shore n) (ys : List Int),
      densityResultWitness result = some (U, ys) ∧ CompactAdmissible G U ys ∧
      densityFractionValue (densityResultFraction result) = compactPairDensity G U ys := by
  cases result with
  | empty => simp [densityResultReportsEmpty] at h
  | attained value U ys ha hv => exact ⟨U, ys, rfl, ha, hv⟩

end Paper2
