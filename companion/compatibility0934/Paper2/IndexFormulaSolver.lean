import Paper2.IndexDegreeSolver
import Paper2.ExecutableDensityCost

/-!
The executable vertex-or-pair output for max(Delta, modified density).
All arithmetic uses the stored integer pairs, with no gcd normalization.
The interpretation as a genuine fractional coloring optimum is deliberately
separate: it requires the matching-polytope characterization, not a definition
of the index by this maximum.
-/

namespace Paper2

inductive IndexWitness {n : Nat} (G : CompactInstance n) where
  | vertex (v : Fin n)
  | pair (U : Shore n) (ys : List Int) (admissible : CompactAdmissible G U ys)

def indexWitnessValue {n : Nat} {G : CompactInstance n} : IndexWitness G → Rat
  | .vertex v => vertexDegreeRatio G v
  | .pair U ys _ => compactPairDensity G U ys

/-- The record stores an exact fraction and a literal lower-bound witness.
Global equality to the coloring optimum is not built into this data type. -/
structure IndexResult {n : Nat} (G : CompactInstance n) where
  value : DensityFraction
  witness : IndexWitness G
  represents : densityFractionValue value = indexWitnessValue witness

def integerFractionLE (a b : DensityFraction) : Prop :=
  a.numerator*b.denominator ≤ b.numerator*a.denominator

instance (a b : DensityFraction) : Decidable (integerFractionLE a b) :=
  inferInstanceAs (Decidable (a.numerator*b.denominator ≤ b.numerator*a.denominator))

theorem integer_fraction_le_iff (a b : DensityFraction) :
    integerFractionLE a b ↔ densityFractionValue a ≤ densityFractionValue b :=
  (positive_fractions_le_iff _ _ _ _ a.denominator_pos b.denominator_pos).symm

def indexVertexResult {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (v : Fin n) : IndexResult G :=
  ⟨degreeFractionFrom G degrees v, .vertex v, degree_fraction_from_value G degrees hd v⟩

/-- Prefer the vertex on equality, exactly as in the manuscript. -/
def finishIndexAtVertex {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (v : Fin n)
    (density : DensityResult G) : IndexResult G :=
  let vertex := indexVertexResult G degrees hd v
  match density with
  | .empty => vertex
  | .attained value U ys ha hv =>
    if integerFractionLE value vertex.value then vertex
    else ⟨value,.pair U ys ha,hv⟩

theorem finish_index_at_vertex_value {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (v : Fin n) (density : DensityResult G) :
    densityFractionValue (finishIndexAtVertex G degrees hd v density).value =
      max (vertexDegreeRatio G v) (densityFractionValue (densityResultFraction density)) := by
  cases density with
  | empty =>
    change densityFractionValue (degreeFractionFrom G degrees v) =
      max (vertexDegreeRatio G v) (densityFractionValue zeroDensityFraction)
    rw [degree_fraction_from_value G degrees hd v,zero_density_fraction_value]
    have h := vertex_degree_ratio_nonnegative G v
    grind
  | attained value U ys ha hv =>
    simp only [finishIndexAtVertex,indexVertexResult,densityResultFraction]
    by_cases h : integerFractionLE value (degreeFractionFrom G degrees v)
    · simp only [h,ite_true]
      have hh := (integer_fraction_le_iff value (degreeFractionFrom G degrees v)).mp h
      rw [degree_fraction_from_value G degrees hd v] at hh ⊢
      grind
    · simp only [h,ite_false]
      have hh : ¬densityFractionValue value ≤ vertexDegreeRatio G v := by
        simpa only [integer_fraction_le_iff,degree_fraction_from_value G degrees hd v] using h
      grind

theorem finish_index_at_vertex_on_tie {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (v : Fin n) (density : DensityResult G)
    (ht : densityFractionValue (densityResultFraction density) ≤ vertexDegreeRatio G v) :
    (finishIndexAtVertex G degrees hd v density).witness = .vertex v := by
  cases density with
  | empty => rfl
  | attained value U ys ha hv =>
    have hh : integerFractionLE value (degreeFractionFrom G degrees v) := by
      apply (integer_fraction_le_iff _ _).mpr
      rw [degree_fraction_from_value G degrees hd v]
      exact ht
    simp only [finishIndexAtVertex,indexVertexResult,hh,ite_true]

def finishIndex {n : Nat} (G : CompactInstance n) (density : DensityResult G) : IndexResult G :=
  let table := degreeVector G
  let v := degreeWinnerFrom G (degreeRead table) (degree_vector_correct G)
  finishIndexAtVertex G (degreeRead table) (degree_vector_correct G) v density

theorem finish_index_value {n : Nat} (G : CompactInstance n) (density : DensityResult G) :
    densityFractionValue (finishIndex G density).value =
      max (degreeBound G) (densityFractionValue (densityResultFraction density)) := by
  unfold finishIndex
  rw [finish_index_at_vertex_value,degree_winner_from_value]

def executableIndexSolver {n : Nat} (G : CompactInstance n) (ha : Active G) : IndexResult G :=
  finishIndex G (executableDensitySolver G ha)

theorem executable_index_solver_formula {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (executableIndexSolver G ha).value =
      max (degreeBound G) (globalDensity G) := by
  unfold executableIndexSolver
  rw [finish_index_value,executable_density_solver_value]

theorem executable_index_solver_fraction_valid {n : Nat} (G : CompactInstance n)
    (ha : Active G) :
    0 ≤ (executableIndexSolver G ha).value.numerator ∧
    0 < (executableIndexSolver G ha).value.denominator :=
  ⟨(executableIndexSolver G ha).value.numerator_nonneg,
    (executableIndexSolver G ha).value.denominator_pos⟩

theorem executable_index_solver_witness_attains_formula {n : Nat} (G : CompactInstance n)
    (ha : Active G) :
    indexWitnessValue (executableIndexSolver G ha).witness =
      max (degreeBound G) (globalDensity G) := by
  rw [← (executableIndexSolver G ha).represents,executable_index_solver_formula]

namespace IndexRAM
open UnitCost

/-- The actual counted cache and winner scan feed the final comparison. The
constant 16 covers pair reads, two products, comparison and result selection. -/
def finish {n : Nat} (G : CompactInstance n) (density : DensityResult G) : Counted (IndexResult G) :=
  let table := DegreeCost.build G
  let hd : ∀ v, degreeRead table.value v = vertexDegree G.support v := by
    rw [DegreeCost.build_value]
    exact degree_vector_correct G
  let v := IndexDegreeCost.winner G table.value hd
  ⟨finishIndexAtVertex G (degreeRead table.value) hd v.value density,
    table.operations+v.operations+16⟩

theorem finish_refines {n : Nat} (G : CompactInstance n) (density : DensityResult G) :
    (finish G density).value = finishIndex G density := by
  simp only [finish,IndexDegreeCost.winner_refines,DegreeCost.build_value,finishIndex]

theorem finish_operations {n : Nat} (G : CompactInstance n) (density : DensityResult G) :
    (finish G density).operations ≤ 16*n+10*G.support.length+22 := by
  have h := IndexDegreeCost.scan_operations G (DegreeCost.build G).value (List.finRange n)
  simp only [List.length_finRange] at h
  simp only [finish,IndexDegreeCost.winner_operations,DegreeCost.build_operations]
  omega

theorem finish_operations_linear {n : Nat} (G : CompactInstance n) (density : DensityResult G) :
    (finish G density).operations ≤ 24*(n+G.support.length+1) := by
  have h := finish_operations G density
  omega

def solve {n : Nat} (G : CompactInstance n) (ha : Active G) : Counted (IndexResult G) :=
  let density := DensityRAM.countedDensitySolver G ha
  let answer := finish G density.value
  ⟨answer.value,density.operations+answer.operations⟩

theorem solve_refines {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (solve G ha).value = executableIndexSolver G ha := by
  simp only [solve,finish_refines,DensityRAM.counted_density_solver_refines,executableIndexSolver]

theorem solve_extra_operations {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (solve G ha).operations ≤ (DensityRAM.countedDensitySolver G ha).operations +
      24*(n+G.support.length+1) := by
  have h := finish_operations_linear G (DensityRAM.countedDensitySolver G ha).value
  unfold solve
  dsimp only
  omega

theorem solve_polynomial_operations {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (solve G ha).operations ≤ DensityRAM.densityOperationBudget n G.support.length +
      24*(n+G.support.length+1) := by
  have h := solve_extra_operations G ha
  have hd := DensityRAM.counted_density_solver_operations G ha
  omega

end IndexRAM
end Paper2
