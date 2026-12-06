import Paper2Math.BlossomNewtonGraphCounted

/-! Support-dimension arithmetic rates for the paired counted implementation.
The concrete separator model is substituted in the final certificate module. -/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2.UnitCost
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph
open Paper2Math.WYZReal

def localEnvelope {n : Nat} (G : CompactInstance n) (C : Nat) : Nat :=
  C+400*(WholeClass.dimension G)^2

theorem scalar_dimension_bound {n : Nat} (G : CompactInstance n) :
    scalarBudget n G.support.length≤60*(WholeClass.dimension G)^2 := by
  have hk := WholeClass.dimension_positive G
  have hn : n≤WholeClass.dimension G := by unfold WholeClass.dimension; omega
  have hm : G.support.length≤WholeClass.dimension G := by unfold WholeClass.dimension; omega
  unfold scalarBudget
  nlinarith

theorem local_envelope_bounds {n : Nat} (G : CompactInstance n) (C : Nat) :
    150*(WholeClass.dimension G)^2+C+scalarBudget n G.support.length+22≤localEnvelope G C ∧
    traceBudget C (scalarBudget n G.support.length)≤3*localEnvelope G C := by
  have hk := WholeClass.dimension_positive G
  have hs := scalar_dimension_bound G
  unfold localEnvelope traceBudget roundBudget
  constructor <;> nlinarith

theorem standard_counted_rate {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    (standardCounted G ha M).operations≤
      2000*WholeClass.dimension G*WholeClass.dimension G*((WholeClass.dimension G).log2+1)*localEnvelope G M.operationBound := by
  have hc := standard_counted_operations G ha M
  have he := local_envelope_bounds G M.operationBound
  have hf := real_iteration_bound_rate (WholeClass.dimension G) (WholeClass.dimension_positive G)
  have hk := WholeClass.dimension_positive G
  have hr : 1≤WholeClass.dimension G*WholeClass.dimension G*((WholeClass.dimension G).log2+1) := by
    have h1 : 1≤WholeClass.dimension G*WholeClass.dimension G := by nlinarith
    nlinarith
  have hm := Nat.mul_le_mul_left (realIterationBound (WholeClass.dimension G)) he.2
  have hm' := Nat.mul_le_mul_right (3*localEnvelope G M.operationBound) hf
  nlinarith

theorem accelerated_counted_rate {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    (acceleratedCounted G ha M).operations≤
      200*WholeClass.dimension G*((WholeClass.dimension G).log2+1)*localEnvelope G M.operationBound := by
  have hc := accelerated_counted_operations G ha M
  have he := local_envelope_bounds G M.operationBound
  have hf := DKNVReal.accelerated_iteration_bound_rate (WholeClass.dimension G) (WholeClass.dimension_positive G)
  unfold DKNVReal.acceleratedIterationBound at hf
  have hk := WholeClass.dimension_positive G
  have hr : 1≤WholeClass.dimension G*((WholeClass.dimension G).log2+1) := by nlinarith
  have hm := Nat.mul_le_mul_left (DKNVReal.acceleratedFuel (WholeClass.dimension G)) he.2
  have hm' := Nat.mul_le_mul_right (3*localEnvelope G M.operationBound) hf
  nlinarith

/-- Correctness and the full query trace refer to the same counted run. -/
theorem standard_counted_correct {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    ∃ answer : IndexAnswer (family G) (base G),
      (standardCounted G ha M).value.result=some answer ∧
      IsRealFractionalIndex G.support G.capacity (answer.value (family G) (base G)) ∧
      answer.value (family G) (base G)=((max (degreeBound G) (WholeClass.gamma G):Rat):ℝ) ∧
      (standardCounted G ha M).value.queries=(standard G ha).queries ∧
      vertexDegreeRatio G (standardCounted G ha M).value.degreeWitness=degreeBound G ∧
      (standardCounted G ha M).value.answerParameter answer=answer.parameter (family G) (base G) := by
  let answer := standardAnswerUsing G (oracle G ha)
  refine ⟨answer,?_,answer_is_fractional_index G ha answer,answer_value G answer,?_,?_,
    standard_output_parameter G ha M answer⟩
  · rw [(standard_counted_refines G ha M).1]
    exact standard_answer_selected G (oracle G ha)
  · rw [(standard_counted_refines G ha M).2.1,(standard_refines G ha).2]
  · rw [(standard_counted_refines G ha M).2.2]
    exact degree_vertex_attains G

theorem accelerated_counted_correct {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    ∃ answer : IndexAnswer (family G) (base G),
      (acceleratedCounted G ha M).value.result=some answer ∧
      IsRealFractionalIndex G.support G.capacity (answer.value (family G) (base G)) ∧
      answer.value (family G) (base G)=((max (degreeBound G) (WholeClass.gamma G):Rat):ℝ) ∧
      (acceleratedCounted G ha M).value.queries=(accelerated G ha).queries ∧
      vertexDegreeRatio G (acceleratedCounted G ha M).value.degreeWitness=degreeBound G ∧
      (acceleratedCounted G ha M).value.answerParameter answer=answer.parameter (family G) (base G) := by
  let answer := acceleratedAnswerUsing G (oracle G ha)
  refine ⟨answer,?_,answer_is_fractional_index G ha answer,answer_value G answer,?_,?_,
    accelerated_output_parameter G ha M answer⟩
  · rw [(accelerated_counted_refines G ha M).1]
    exact accelerated_answer_selected G (oracle G ha)
  · rw [(accelerated_counted_refines G ha M).2.1,(accelerated_refines G ha).2]
  · rw [(accelerated_counted_refines G ha M).2.2]
    exact degree_vertex_attains G

end Paper2Math.BlossomGraphCost
