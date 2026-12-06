import Paper2Math.BlossomNewtonGraphCountedBounds
import Paper2Math.BlossomNewtonConcreteCost

/-! Unconditional concrete Appendix B solver certificates. The separation,
flow/tree construction, original-cost reconstruction, packed output, local
scalar arithmetic, degree setup, and support-only fuel have all been charged. -/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2.UnitCost
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph
open scoped Rat

abbrev standardSolver {n : Nat} (G : CompactInstance n) (ha : Active G) : Counted (Run G) :=
  standardCounted G ha (concreteModel G ha)

abbrev acceleratedSolver {n : Nat} (G : CompactInstance n) (ha : Active G) : Counted (Run G) :=
  acceleratedCounted G ha (concreteModel G ha)

theorem concrete_envelope_bound {n : Nat} (G : CompactInstance n) :
    localEnvelope G (concreteOracleBudget n G.support.length)≤
      2000000*(n+1)^2*(G.support.length+n)^2 := by
  have hm : 0<G.support.length := by
    cases hs : G.support with
    | nil => exact False.elim (G.support_nonempty hs)
    | cons e es => simp only [List.length_cons]; omega
  have hk : WholeClass.dimension G≤3*(G.support.length+n) := by unfold WholeClass.dimension; omega
  have hk2 : (WholeClass.dimension G)^2≤9*(G.support.length+n)^2 := by nlinarith
  have hn : 1≤(n+1)^2 := by nlinarith
  have hp := Nat.mul_le_mul_right ((G.support.length+n)^2) hn
  simp only [Nat.one_mul] at hp
  unfold localEnvelope concreteOracleBudget
  nlinarith

theorem standard_solver_operations {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (standardSolver G ha).operations≤
      4000000000*WholeClass.dimension G*WholeClass.dimension G*((WholeClass.dimension G).log2+1)*
        (n+1)^2*(G.support.length+n)^2 := by
  have hc := standard_counted_rate G ha (concreteModel G ha)
  have he := concrete_envelope_bound G
  change localEnvelope G (concreteModel G ha).operationBound≤_ at he
  have hh := Nat.mul_le_mul_left
    (2000*WholeClass.dimension G*WholeClass.dimension G*((WholeClass.dimension G).log2+1)) he
  exact le_trans hc (by nlinarith)

theorem accelerated_solver_operations {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (acceleratedSolver G ha).operations≤
      400000000*WholeClass.dimension G*((WholeClass.dimension G).log2+1)*
        (n+1)^2*(G.support.length+n)^2 := by
  have hc := accelerated_counted_rate G ha (concreteModel G ha)
  have he := concrete_envelope_bound G
  change localEnvelope G (concreteModel G ha).operationBound≤_ at he
  have hh := Nat.mul_le_mul_left
    (200*WholeClass.dimension G*((WholeClass.dimension G).log2+1)) he
  exact le_trans hc (by nlinarith)

theorem standard_solver_trace {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (standardSolver G ha).value.queries=(standard G ha).queries :=
  (standard_counted_refines G ha (concreteModel G ha)).2.1.trans (standard_refines G ha).2.symm

theorem accelerated_solver_trace {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (acceleratedSolver G ha).value.queries=(accelerated G ha).queries :=
  (accelerated_counted_refines G ha (concreteModel G ha)).2.1.trans (accelerated_refines G ha).2.symm

/-- All quantifiers range over the actual paired counted run. Its stored output
parameter is one of those queries, and its retained vertex attains the degree
bound. The density answer itself retains the positive-denominator generating
pair even if the terminal oracle returns a zero-denominator row. -/
theorem standard_solver_certificate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    ∃ answer : IndexAnswer (family G) (base G),
      (standardSolver G ha).value.result=some answer ∧
      IsRealFractionalIndex G.support G.capacity (answer.value (family G) (base G)) ∧
      answer.value (family G) (base G)=((max (degreeBound G) (WholeClass.gamma G):Rat):ℝ) ∧
      (standardSolver G ha).value.queries.length≤
        401*WholeClass.dimension G*WholeClass.dimension G*((WholeClass.dimension G).log2+1) ∧
      (∀ p∈(standardSolver G ha).value.queries,degreeBound G≤p.numerator/.(p.denominator:Int)) ∧
      (∀ p∈(standardSolver G ha).value.queries,
        signedBitLength p.numerator≤parameterBitIncrement (totalMultiplicity G.support)+2 ∧
        magnitudeBitLength (p.denominator:Int)≤parameterBitIncrement (totalMultiplicity G.support)+1) ∧
      (standardSolver G ha).value.answerParameter answer∈(standardSolver G ha).value.queries ∧
      vertexDegreeRatio G (standardSolver G ha).value.degreeWitness=degreeBound G ∧
      (standardSolver G ha).operations≤
        4000000000*WholeClass.dimension G*WholeClass.dimension G*((WholeClass.dimension G).log2+1)*
          (n+1)^2*(G.support.length+n)^2 := by
  obtain ⟨answer,ho,hfi,hv,hc,hd,hb,hp⟩ := standard_complete_certificate G ha
  refine ⟨answer,?_,hfi,hv,?_,?_,?_,?_,?_,standard_solver_operations G ha⟩
  · rw [(standard_counted_refines G ha (concreteModel G ha)).1,← (standard_refines G ha).1]
    exact ho
  · rw [standard_solver_trace]; exact hc
  · rw [standard_solver_trace]; exact hd
  · rw [standard_solver_trace]; exact hb
  · rw [standard_output_parameter,standard_solver_trace]; exact hp
  · rw [(standard_counted_refines G ha (concreteModel G ha)).2.2]
    exact degree_vertex_attains G

theorem accelerated_solver_certificate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    ∃ answer : IndexAnswer (family G) (base G),
      (acceleratedSolver G ha).value.result=some answer ∧
      IsRealFractionalIndex G.support G.capacity (answer.value (family G) (base G)) ∧
      answer.value (family G) (base G)=((max (degreeBound G) (WholeClass.gamma G):Rat):ℝ) ∧
      (acceleratedSolver G ha).value.queries.length≤
        100*WholeClass.dimension G*((WholeClass.dimension G).log2+1) ∧
      (∀ p∈(acceleratedSolver G ha).value.queries,degreeBound G≤p.numerator/.(p.denominator:Int)) ∧
      (∀ p∈(acceleratedSolver G ha).value.queries,
        signedBitLength p.numerator≤50*WholeClass.dimension G*((WholeClass.dimension G).log2+1)*
          ((totalMultiplicity G.support+1).log2+5)+2 ∧
        magnitudeBitLength (p.denominator:Int)≤50*WholeClass.dimension G*((WholeClass.dimension G).log2+1)*
          ((totalMultiplicity G.support+1).log2+5)+1) ∧
      (acceleratedSolver G ha).value.answerParameter answer∈(acceleratedSolver G ha).value.queries ∧
      vertexDegreeRatio G (acceleratedSolver G ha).value.degreeWitness=degreeBound G ∧
      (acceleratedSolver G ha).operations≤
        400000000*WholeClass.dimension G*((WholeClass.dimension G).log2+1)*
          (n+1)^2*(G.support.length+n)^2 := by
  obtain ⟨answer,ho,hfi,hv,hc,hd,hb,hp⟩ := accelerated_complete_certificate G ha
  refine ⟨answer,?_,hfi,hv,?_,?_,?_,?_,?_,accelerated_solver_operations G ha⟩
  · rw [(accelerated_counted_refines G ha (concreteModel G ha)).1,← (accelerated_refines G ha).1]
    exact ho
  · rw [accelerated_solver_trace]; exact hc
  · rw [accelerated_solver_trace]; exact hd
  · rw [accelerated_solver_trace]; exact hb
  · rw [accelerated_output_parameter,accelerated_solver_trace]; exact hp
  · rw [(accelerated_counted_refines G ha (concreteModel G ha)).2.2]
    exact degree_vertex_attains G

end Paper2Math.BlossomGraphCost
