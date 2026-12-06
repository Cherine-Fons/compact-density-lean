import Paper2Math.BlossomNewtonGraphBounds
import Paper2Math.BlossomNewtonExecution
import Paper2Math.LRTWholeClassBridge

/-!
The Appendix B outer algorithms instantiated with the proved whole-class LRT
cut-tree solver. The exported certificates contain no assumed separation,
cut-tree, flow, WYZ, DKNV or positive-family oracle correctness theorem.
-/
noncomputable section
namespace Paper2Math.BlossomGraph
open Paper2
open Paper2Math.BlossomNewton
open Paper2Math.WYZReal
open scoped Rat

theorem stored_value_cast (p : StoredParameter) :
    ((p.numerator /. (p.denominator : Int) : Rat) : ℝ) = realValue p := by
  simp only [Rat.cast_divInt,Int.cast_natCast,realValue]

theorem stored_degree_feasible {n : Nat} (G : CompactInstance n) (p : StoredParameter)
    (hp : realValue (base G) ≤ realValue p) :
    degreeBound G ≤ p.numerator /. (p.denominator : Int) := by
  have hr : (degreeBound G : ℝ) ≤ ((p.numerator /. (p.denominator : Int) : Rat) : ℝ) := by
    simpa only [base_value,stored_value_cast] using hp
  exact_mod_cast hr

def oracle {n : Nat} (G : CompactInstance n) (ha : Active G) : Oracle (family G) (base G) where
  solve p := LRTWholeClass.solve G p.numerator (p.denominator : Int)
  none_iff := by
    intro p _
    rw [LRTWholeClass.solve_none_iff]
    simp only [family,List.eq_nil_iff_forall_not_mem,WholeClass.mem_full_domain_iff,not_exists]
  correct := by
    intro p hp x hx
    have hnu : (0 : Int) < p.denominator := by exact_mod_cast p.denominator_pos
    have hc := LRTWholeClass.solve_correct G ha p.numerator (p.denominator : Int) hnu
      (stored_degree_feasible G p hp) x hx
    refine ⟨(WholeClass.mem_full_domain_iff G x).mpr hc.1,?_⟩
    intro y hy
    exact hc.2 y ((WholeClass.mem_full_domain_iff G y).mp hy)

def standard {n : Nat} (G : CompactInstance n) (ha : Active G) :
    Traced (Option (IndexAnswer (family G) (base G))) :=
  standardRun (family G) (base G) (oracle G ha) (realIterationBound (WholeClass.dimension G))

def accelerated {n : Nat} (G : CompactInstance n) (ha : Active G) :
    Traced (Option (IndexAnswer (family G) (base G))) :=
  acceleratedRun (family G) (base G) (oracle G ha) (DKNVReal.acceleratedFuel (WholeClass.dimension G))

theorem standard_refines {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (standard G ha).value=standardUsing G (oracle G ha) ∧
      (standard G ha).queries=standardTrace G (oracle G ha) :=
  standard_run_refines (family G) (base G) (oracle G ha) _

theorem accelerated_refines {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (accelerated G ha).value=acceleratedUsing G (oracle G ha) ∧
      (accelerated G ha).queries=acceleratedTrace G (oracle G ha) :=
  accelerated_run_refines (family G) (base G) (oracle G ha) _

/-- Startup is included. A standard-root query is included. An accelerated
reflection is counted only if it was actually queried, even when rejected. -/
theorem standard_complete_certificate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    ∃ answer : IndexAnswer (family G) (base G),
      (standard G ha).value=some answer ∧
      IsRealFractionalIndex G.support G.capacity (answer.value (family G) (base G)) ∧
      answer.value (family G) (base G) = ((max (degreeBound G) (WholeClass.gamma G) : Rat) : ℝ) ∧
      (standard G ha).queries.length ≤
        401 * WholeClass.dimension G * WholeClass.dimension G * ((WholeClass.dimension G).log2+1) ∧
      (∀ p ∈ (standard G ha).queries, degreeBound G ≤ p.numerator /. (p.denominator : Int)) ∧
      (∀ p ∈ (standard G ha).queries,
        signedBitLength p.numerator ≤ parameterBitIncrement (totalMultiplicity G.support)+2 ∧
        magnitudeBitLength (p.denominator : Int) ≤ parameterBitIncrement (totalMultiplicity G.support)+1) ∧
      answer.parameter (family G) (base G) ∈ (standard G ha).queries := by
  let answer := standardAnswerUsing G (oracle G ha)
  refine ⟨answer,?_,answer_is_fractional_index G ha answer,answer_value G answer,?_,?_,?_,?_⟩
  · rw [(standard_refines G ha).1]
    exact standard_answer_selected G (oracle G ha)
  · rw [(standard_refines G ha).2]
    exact standard_trace_count G (oracle G ha)
  · intro p hp
    rw [(standard_refines G ha).2] at hp
    apply stored_degree_feasible
    rw [base_value]
    exact standard_query_degree_feasible G (oracle G ha) p hp
  · intro p hp
    rw [(standard_refines G ha).2] at hp
    exact standard_query_parameter_bits G ha (oracle G ha) p hp
  · rw [(standard_refines G ha).2]
    exact standard_output_queried (family G) (base G) (oracle G ha) _ _
      (standard_answer_selected G (oracle G ha))

theorem accelerated_complete_certificate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    ∃ answer : IndexAnswer (family G) (base G),
      (accelerated G ha).value=some answer ∧
      IsRealFractionalIndex G.support G.capacity (answer.value (family G) (base G)) ∧
      answer.value (family G) (base G) = ((max (degreeBound G) (WholeClass.gamma G) : Rat) : ℝ) ∧
      (accelerated G ha).queries.length ≤
        100 * WholeClass.dimension G * ((WholeClass.dimension G).log2+1) ∧
      (∀ p ∈ (accelerated G ha).queries, degreeBound G ≤ p.numerator /. (p.denominator : Int)) ∧
      (∀ p ∈ (accelerated G ha).queries,
        signedBitLength p.numerator ≤ 50 * WholeClass.dimension G * ((WholeClass.dimension G).log2+1) *
          ((totalMultiplicity G.support+1).log2+5)+2 ∧
        magnitudeBitLength (p.denominator : Int) ≤ 50 * WholeClass.dimension G *
          ((WholeClass.dimension G).log2+1) * ((totalMultiplicity G.support+1).log2+5)+1) ∧
      answer.parameter (family G) (base G) ∈ (accelerated G ha).queries := by
  let answer := acceleratedAnswerUsing G (oracle G ha)
  refine ⟨answer,?_,answer_is_fractional_index G ha answer,answer_value G answer,?_,?_,?_,?_⟩
  · rw [(accelerated_refines G ha).1]
    exact accelerated_answer_selected G (oracle G ha)
  · rw [(accelerated_refines G ha).2]
    exact accelerated_trace_count G (oracle G ha)
  · intro p hp
    rw [(accelerated_refines G ha).2] at hp
    apply stored_degree_feasible
    rw [base_value]
    exact accelerated_query_degree_feasible G (oracle G ha) p hp
  · intro p hp
    rw [(accelerated_refines G ha).2] at hp
    exact accelerated_query_parameter_bits G ha (oracle G ha) p hp
  · rw [(accelerated_refines G ha).2]
    exact accelerated_output_queried (family G) (base G) (oracle G ha) _ _
      (accelerated_answer_selected G (oracle G ha))

end Paper2Math.BlossomGraph
