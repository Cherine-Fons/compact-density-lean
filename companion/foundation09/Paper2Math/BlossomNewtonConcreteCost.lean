import Paper2Math.BlossomNewtonGraphCost
import Paper2Math.LRTWholeClassMaterialization

/-!
The outer counted solver's oracle model instantiated by the actual compact
graph implementation: original table preparation, one concrete cut tree,
reduced blossom scans, original-cost reconstruction, and Boolean output
materialization. The operation bound is a proved property of this execution;
no oracle cost or correctness hypothesis remains in this factory.
-/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph

def concreteOracleBudget (n m : Nat) : Nat :=
  1000000*(n+1)^2*(m+n)^2

def concreteModel {n : Nat} (G : CompactInstance n) (ha : Active G) : Model G ha where
  solveCounted := LRTWholeClass.RAM.solveCounted G
  refines := LRTWholeClass.RAM.solve_counted_refines G
  operationBound := concreteOracleBudget n G.support.length
  operations_le := fun p _ => LRTWholeClass.RAM.solve_counted_operations G p

theorem concrete_model_refines {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) :
    ((concreteModel G ha).solveCounted p).value.map (erasePair G) =
      (oracle G ha).solve p :=
  (concreteModel G ha).refines p

/-- Even the accounting bound itself needs no radial-feasibility hypothesis.
Correctness of the graph oracle is invoked on the feasible range by the
outer model and its query theorem. -/
theorem concrete_model_operations {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) :
    ((concreteModel G ha).solveCounted p).operations ≤
      concreteOracleBudget n G.support.length :=
  LRTWholeClass.RAM.solve_counted_operations G p

end Paper2Math.BlossomGraphCost
