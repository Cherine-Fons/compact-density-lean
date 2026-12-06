import Paper2Math.BlossomNewtonGraphInitial
import Paper2Math.BlossomNewtonGraphSetup

/-! Complete counted Appendix B algorithms: degree initialization, initial
separation, support-only fuel, cached standard/reflected steps, and witnesses. -/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2.UnitCost
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph
open Paper2Math.WYZReal

def standardWithBase {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : p=base G) (fuel : Nat) :
    Counted (Traced (Option (IndexAnswer (family G) (base G)))) :=
  let initial := initialCounted G ha M p hp
  match initial.value with
  | .degree bound => ⟨⟨some (.degree bound),[p]⟩,initial.operations+8⟩
  | .iterate st =>
    let rest := standardLoopCounted G ha M fuel st
    ⟨⟨rest.value.value.map IndexAnswer.density,p::rest.value.queries⟩,initial.operations+rest.operations+8⟩

theorem standard_with_base_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : p=base G) (fuel : Nat) :
    (standardWithBase G ha M p hp fuel).value.value=standardSolveWithFuel (family G) (base G) (oracle G ha) fuel ∧
    (standardWithBase G ha M p hp fuel).value.queries=standardQueriesWithFuel (family G) (base G) (oracle G ha) fuel := by
  subst p
  have hs := initial_counted_refines G ha M (base G) rfl
  cases he : (initialCounted G ha M (base G) rfl).value with
  | degree bound =>
    have hh : initialQuery (family G) (base G) (oracle G ha)=.degree bound := by
      rw [← hs,he]; rfl
    simp only [standardWithBase,he,standardSolveWithFuel,standardQueriesWithFuel,hh]
    constructor <;> trivial
  | iterate st =>
    have hh : initialQuery (family G) (base G) (oracle G ha)=.iterate st.state := by
      rw [← hs,he]; rfl
    simp only [standardWithBase,he,standardSolveWithFuel,standardQueriesWithFuel,hh]
    exact ⟨congrArg (Option.map IndexAnswer.density) (standard_loop_counted_refines G ha M fuel st).1,
      congrArg (List.cons (base G)) (standard_loop_counted_refines G ha M fuel st).2⟩

theorem standard_with_base_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : p=base G) (fuel : Nat) :
    (standardWithBase G ha M p hp fuel).operations≤M.operationBound+scalarBudget n G.support.length+22+
      fuel*traceBudget M.operationBound (scalarBudget n G.support.length) := by
  have hi := initial_counted_operations G ha M p hp
  simp only [standardWithBase]
  split
  · dsimp only; omega
  · rename_i st he
    have hl := standard_loop_counted_operations G ha M fuel st
    dsimp only
    omega

def acceleratedWithBase {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : p=base G) (fuel : Nat) :
    Counted (Traced (Option (IndexAnswer (family G) (base G)))) :=
  let initial := initialCounted G ha M p hp
  match initial.value with
  | .degree bound => ⟨⟨some (.degree bound),[p]⟩,initial.operations+8⟩
  | .iterate st =>
    let rest := acceleratedLoopCounted G ha M fuel st
    ⟨⟨rest.value.value.map IndexAnswer.density,p::rest.value.queries⟩,initial.operations+rest.operations+8⟩

theorem accelerated_with_base_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : p=base G) (fuel : Nat) :
    (acceleratedWithBase G ha M p hp fuel).value.value=acceleratedSolveWithFuel (family G) (base G) (oracle G ha) fuel ∧
    (acceleratedWithBase G ha M p hp fuel).value.queries=acceleratedQueriesWithFuel (family G) (base G) (oracle G ha) fuel := by
  subst p
  have hs := initial_counted_refines G ha M (base G) rfl
  cases he : (initialCounted G ha M (base G) rfl).value with
  | degree bound =>
    have hh : initialQuery (family G) (base G) (oracle G ha)=.degree bound := by
      rw [← hs,he]; rfl
    simp only [acceleratedWithBase,he,acceleratedSolveWithFuel,acceleratedQueriesWithFuel,hh]
    constructor <;> trivial
  | iterate st =>
    have hh : initialQuery (family G) (base G) (oracle G ha)=.iterate st.state := by
      rw [← hs,he]; rfl
    simp only [acceleratedWithBase,he,acceleratedSolveWithFuel,acceleratedQueriesWithFuel,hh]
    exact ⟨congrArg (Option.map IndexAnswer.density) (accelerated_loop_counted_refines G ha M fuel st).1,
      congrArg (List.cons (base G)) (accelerated_loop_counted_refines G ha M fuel st).2⟩

theorem accelerated_with_base_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : p=base G) (fuel : Nat) :
    (acceleratedWithBase G ha M p hp fuel).operations≤M.operationBound+scalarBudget n G.support.length+22+
      fuel*traceBudget M.operationBound (scalarBudget n G.support.length) := by
  have hi := initial_counted_operations G ha M p hp
  simp only [acceleratedWithBase]
  split
  · dsimp only; omega
  · rename_i st he
    have hl := accelerated_loop_counted_operations G ha M fuel st
    dsimp only
    omega

/-- The actual degree witness is retained even when the density branch wins;
this avoids an uncounted postprocessing vertex scan on a degree exit. -/
structure Run {n : Nat} (G : CompactInstance n) where
  result : Option (IndexAnswer (family G) (base G))
  queries : List StoredParameter
  degreeWitness : Fin n
  degreeParameter : StoredParameter

def standardCounted {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) : Counted (Run G) :=
  let degree := degreeSetup G
  let fuel := standardFuelCounted G
  let run := standardWithBase G ha M degree.value.1 (degree_setup_value G).1 fuel.value
  ⟨⟨run.value.value,run.value.queries,degree.value.2,degree.value.1⟩,degree.operations+fuel.operations+run.operations+10⟩

theorem standard_counted_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    (standardCounted G ha M).value.result=standardUsing G (oracle G ha) ∧
    (standardCounted G ha M).value.queries=standardTrace G (oracle G ha) ∧
    (standardCounted G ha M).value.degreeWitness=degreeVertex G := by
  have hr := standard_with_base_refines G ha M (degreeSetup G).value.1 (degree_setup_value G).1
    (standardFuelCounted G).value
  refine ⟨?_,?_,(degree_setup_value G).2⟩
  · simpa only [standardCounted,standard_fuel_counted_value,standardUsing] using hr.1
  · simpa only [standardCounted,standard_fuel_counted_value,standardTrace] using hr.2

theorem standard_counted_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    (standardCounted G ha M).operations≤150*(WholeClass.dimension G)^2+
      M.operationBound+scalarBudget n G.support.length+22+
      realIterationBound (WholeClass.dimension G)*traceBudget M.operationBound (scalarBudget n G.support.length) := by
  have hs := (setup_operations_bound G).1
  have hr := standard_with_base_operations G ha M (degreeSetup G).value.1 (degree_setup_value G).1
    (standardFuelCounted G).value
  simp only [standardCounted]
  calc
    _ ≤ 150*(WholeClass.dimension G)^2+M.operationBound+scalarBudget n G.support.length+22+
        (standardFuelCounted G).value*traceBudget M.operationBound (scalarBudget n G.support.length) := by omega
    _ = _ := by rw [standard_fuel_counted_value]

def acceleratedCounted {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) : Counted (Run G) :=
  let degree := degreeSetup G
  let fuel := acceleratedFuelCounted G
  let run := acceleratedWithBase G ha M degree.value.1 (degree_setup_value G).1 fuel.value
  ⟨⟨run.value.value,run.value.queries,degree.value.2,degree.value.1⟩,degree.operations+fuel.operations+run.operations+10⟩

theorem accelerated_counted_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    (acceleratedCounted G ha M).value.result=acceleratedUsing G (oracle G ha) ∧
    (acceleratedCounted G ha M).value.queries=acceleratedTrace G (oracle G ha) ∧
    (acceleratedCounted G ha M).value.degreeWitness=degreeVertex G := by
  have hr := accelerated_with_base_refines G ha M (degreeSetup G).value.1 (degree_setup_value G).1
    (acceleratedFuelCounted G).value
  refine ⟨?_,?_,(degree_setup_value G).2⟩
  · simpa only [acceleratedCounted,accelerated_fuel_counted_value,acceleratedUsing] using hr.1
  · simpa only [acceleratedCounted,accelerated_fuel_counted_value,acceleratedTrace] using hr.2

theorem accelerated_counted_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    (acceleratedCounted G ha M).operations≤150*(WholeClass.dimension G)^2+
      M.operationBound+scalarBudget n G.support.length+22+
      DKNVReal.acceleratedFuel (WholeClass.dimension G)*traceBudget M.operationBound (scalarBudget n G.support.length) := by
  have hs := (setup_operations_bound G).2
  have hr := accelerated_with_base_operations G ha M (degreeSetup G).value.1 (degree_setup_value G).1
    (acceleratedFuelCounted G).value
  simp only [acceleratedCounted]
  calc
    _ ≤ 150*(WholeClass.dimension G)^2+M.operationBound+scalarBudget n G.support.length+22+
        (acceleratedFuelCounted G).value*traceBudget M.operationBound (scalarBudget n G.support.length) := by omega
    _ = _ := by rw [accelerated_fuel_counted_value]

/-- Read the stored numerator/denominator without rebuilding the degree array. -/
def Run.answerParameter {n : Nat} {G : CompactInstance n} (run : Run G) :
    IndexAnswer (family G) (base G) → StoredParameter
  | .degree _ => run.degreeParameter
  | .density answer => answer.parameter

theorem standard_output_parameter {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (answer : IndexAnswer (family G) (base G)) :
    (standardCounted G ha M).value.answerParameter answer=answer.parameter (family G) (base G) := by
  cases answer with
  | degree bound => exact (degree_setup_value G).1
  | density answer => rfl

theorem accelerated_output_parameter {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (answer : IndexAnswer (family G) (base G)) :
    (acceleratedCounted G ha M).value.answerParameter answer=answer.parameter (family G) (base G) := by
  cases answer with
  | degree bound => exact (degree_setup_value G).1
  | density answer => rfl

end Paper2Math.BlossomGraphCost
