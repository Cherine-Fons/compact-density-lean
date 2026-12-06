import Paper2Math.BlossomNewtonGraphModel
import Paper2Math.BlossomNewtonOutput

/-! Graph-specific termination, output, query and parameter certificates.
These are parameterized by the exact radial oracle; the separate concrete
LRT instantiation supplies that oracle without an unproved assumption. -/
noncomputable section
namespace Paper2Math.BlossomGraph
open Paper2
open Paper2Math.BlossomNewton
open Paper2Math.WYZReal

def standardUsing {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :=
  standardSolveWithFuel (family G) (base G) O (realIterationBound (WholeClass.dimension G))

def acceleratedUsing {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :=
  acceleratedSolveWithFuel (family G) (base G) O (DKNVReal.acceleratedFuel (WholeClass.dimension G))

theorem standard_terminates {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :
    ∃ answer, standardUsing G O=some answer :=
  standard_solver_terminates (family G) (base G) O (WholeClass.dimension G)
    (coefficientsC G) (coefficientsH G) (WholeClass.bits G)
    (coefficients_c_length G) (coefficients_h_length G) (WholeClass.bits_length G)
    (c_linear G) (h_linear G)

theorem accelerated_terminates {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :
    ∃ answer, acceleratedUsing G O=some answer :=
  accelerated_solver_terminates (family G) (base G) O (WholeClass.dimension G)
    (coefficientsC G) (coefficientsH G) (WholeClass.bits G)
    (coefficients_c_length G) (coefficients_h_length G) (WholeClass.bits_length G)
    (c_linear G) (h_linear G)

def standardAnswerUsing {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :
    IndexAnswer (family G) (base G) :=
  match he : standardUsing G O with
  | none => False.elim (by obtain ⟨a,ha⟩ := standard_terminates G O; rw [he] at ha; contradiction)
  | some answer => answer

def acceleratedAnswerUsing {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :
    IndexAnswer (family G) (base G) :=
  match he : acceleratedUsing G O with
  | none => False.elim (by obtain ⟨a,ha⟩ := accelerated_terminates G O; rw [he] at ha; contradiction)
  | some answer => answer

theorem standard_answer_selected {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :
    standardUsing G O=some (standardAnswerUsing G O) := by
  unfold standardAnswerUsing
  split
  · rename_i he
    obtain ⟨a,ha⟩ := standard_terminates G O
    rw [he] at ha
    contradiction
  · assumption

theorem accelerated_answer_selected {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :
    acceleratedUsing G O=some (acceleratedAnswerUsing G O) := by
  unfold acceleratedAnswerUsing
  split
  · rename_i he
    obtain ⟨a,ha⟩ := accelerated_terminates G O
    rw [he] at ha
    contradiction
  · assumption

def standardTrace {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :=
  standardQueriesWithFuel (family G) (base G) O (realIterationBound (WholeClass.dimension G))

def acceleratedTrace {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :=
  acceleratedQueriesWithFuel (family G) (base G) O (DKNVReal.acceleratedFuel (WholeClass.dimension G))

theorem standard_trace_count {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :
    (standardTrace G O).length ≤
      401 * WholeClass.dimension G * WholeClass.dimension G * ((WholeClass.dimension G).log2+1) :=
  standard_query_rate (family G) (base G) O _ (WholeClass.dimension_positive G)

theorem accelerated_trace_count {n : Nat} (G : CompactInstance n) (O : Oracle (family G) (base G)) :
    (acceleratedTrace G O).length ≤
      100 * WholeClass.dimension G * ((WholeClass.dimension G).log2+1) :=
  accelerated_query_rate (family G) (base G) O _ (WholeClass.dimension_positive G)

theorem standard_query_degree_feasible {n : Nat} (G : CompactInstance n)
    (O : Oracle (family G) (base G)) (p : StoredParameter) (hp : p ∈ standardTrace G O) :
    (degreeBound G : ℝ) ≤ realValue p := by
  rw [← base_value]
  exact standard_queries_feasible (family G) (base G) O _ p hp

theorem accelerated_query_degree_feasible {n : Nat} (G : CompactInstance n)
    (O : Oracle (family G) (base G)) (p : StoredParameter) (hp : p ∈ acceleratedTrace G O) :
    (degreeBound G : ℝ) ≤ realValue p := by
  rw [← base_value]
  exact accelerated_queries_feasible (family G) (base G) O _ p hp

theorem standard_query_parameter_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (O : Oracle (family G) (base G)) (p : StoredParameter) (hp : p ∈ standardTrace G O) :
    signedBitLength p.numerator ≤ parameterBitIncrement (totalMultiplicity G.support)+2 ∧
      magnitudeBitLength (p.denominator : Int) ≤ parameterBitIncrement (totalMultiplicity G.support)+1 :=
  standard_query_bits (family G) (base G) O _ (data_bound G ha) (base_height G ha) _ p hp

theorem accelerated_query_parameter_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (O : Oracle (family G) (base G)) (p : StoredParameter) (hp : p ∈ acceleratedTrace G O) :
    signedBitLength p.numerator ≤ 50 * WholeClass.dimension G * ((WholeClass.dimension G).log2+1) *
      ((totalMultiplicity G.support+1).log2+5)+2 ∧
      magnitudeBitLength (p.denominator : Int) ≤ 50 * WholeClass.dimension G *
        ((WholeClass.dimension G).log2+1) * ((totalMultiplicity G.support+1).log2+5)+1 :=
  accelerated_query_bits_rate (family G) (base G) O _ (data_bound G ha) (base_height G ha)
    _ (WholeClass.dimension_positive G) p hp

theorem standard_output_parameter_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (O : Oracle (family G) (base G)) :
    let p := (standardAnswerUsing G O).parameter (family G) (base G)
    signedBitLength p.numerator ≤ parameterBitIncrement (totalMultiplicity G.support)+2 ∧
      magnitudeBitLength (p.denominator : Int) ≤ parameterBitIncrement (totalMultiplicity G.support)+1 :=
  standard_query_parameter_bits G ha O _ (standard_output_queried (family G) (base G) O _ _
    (standard_answer_selected G O))

theorem accelerated_output_parameter_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (O : Oracle (family G) (base G)) :
    let p := (acceleratedAnswerUsing G O).parameter (family G) (base G)
    signedBitLength p.numerator ≤ 50 * WholeClass.dimension G * ((WholeClass.dimension G).log2+1) *
      ((totalMultiplicity G.support+1).log2+5)+2 ∧
      magnitudeBitLength (p.denominator : Int) ≤ 50 * WholeClass.dimension G *
        ((WholeClass.dimension G).log2+1) * ((totalMultiplicity G.support+1).log2+5)+1 :=
  accelerated_query_parameter_bits G ha O _ (accelerated_output_queried (family G) (base G) O _ _
    (accelerated_answer_selected G O))

def returnedPair {n : Nat} (G : CompactInstance n) : IndexAnswer (family G) (base G) → Option (WholeClass.Pair G)
  | .degree _ => none
  | .density answer => some answer.witness

theorem above_degree_returned_pair {n : Nat} (G : CompactInstance n) (ha : Active G)
    (answer : IndexAnswer (family G) (base G)) (hstrict : degreeBound G < globalDensity G) :
    ∃ p, returnedPair G answer=some p ∧ WholeClass.WPlus G p ∧
      WholeClass.ratio G p=globalDensity G := by
  have hv := answer_value G answer
  rw [WholeClass.active_whole_class_index_envelope G ha,max_eq_right hstrict.le] at hv
  cases answer with
  | degree bound =>
    have hd : realValue (base G)=(globalDensity G : ℝ) := hv
    rw [base_value] at hd
    have hd' : degreeBound G=globalDensity G := by exact_mod_cast hd
    exact False.elim (ne_of_lt hstrict hd')
  | density answer =>
    refine ⟨answer.witness,rfl,?_,?_⟩
    · exact (positive_member G answer.witness).mp
        ((mem_positive_domain (family G) _).mpr ⟨answer.member,answer.positive⟩)
    · have hr : (WholeClass.ratio G answer.witness : ℝ)=(globalDensity G : ℝ) := by
        rw [pair_ratio_cast,← answer.attained]
        exact hv
      exact_mod_cast hr

end Paper2Math.BlossomGraph
