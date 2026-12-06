import Paper2Math.BlossomNewtonCertificate

/-! Actual output witnesses and the one-query degree exit of the counted
solver. No postprocessing oracle call, ratio reduction or degree scan occurs. -/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph

theorem standard_solver_density_witness {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hstrict : degreeBound G<globalDensity G) :
    ∃ (answer : IndexAnswer (family G) (base G)) (p : WholeClass.Pair G),
      (standardSolver G ha).value.result=some answer ∧
      returnedPair G answer=some p ∧ WholeClass.WPlus G p ∧
      WholeClass.ratio G p=globalDensity G := by
  obtain ⟨answer,ho,_⟩ := standard_solver_certificate G ha
  obtain ⟨p,hp,hw,hv⟩ := above_degree_returned_pair G ha answer hstrict
  exact ⟨answer,p,ho,hp,hw,hv⟩

theorem standard_solver_gamma_witness {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hstrict : degreeBound G<WholeClass.gamma G) :
    ∃ (answer : IndexAnswer (family G) (base G)) (p : WholeClass.Pair G),
      (standardSolver G ha).value.result=some answer ∧
      returnedPair G answer=some p ∧ WholeClass.WPlus G p ∧
      WholeClass.ratio G p=globalDensity G :=
  standard_solver_density_witness G ha (lt_of_lt_of_le hstrict (WholeClass.gamma_le_density G))

theorem standard_solver_degree_exit {n : Nat} (G : CompactInstance n) (ha : Active G)
    (bound : ∀ x∈positiveDomain (family G),
      ((family G).A x:ℝ)/((family G).B x:ℝ)≤realValue (base G))
    (hdegree : initialQuery (family G) (base G) (oracle G ha)=.degree bound) :
    (standardSolver G ha).value.result=some (.degree bound) ∧
    (standardSolver G ha).value.queries=[base G] := by
  rw [(standard_counted_refines G ha (concreteModel G ha)).1,
    (standard_counted_refines G ha (concreteModel G ha)).2.1]
  simp only [standardUsing,standardSolveWithFuel,standardTrace,standardQueriesWithFuel,hdegree]
  constructor <;> trivial

theorem accelerated_solver_density_witness {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hstrict : degreeBound G<globalDensity G) :
    ∃ (answer : IndexAnswer (family G) (base G)) (p : WholeClass.Pair G),
      (acceleratedSolver G ha).value.result=some answer ∧
      returnedPair G answer=some p ∧ WholeClass.WPlus G p ∧
      WholeClass.ratio G p=globalDensity G := by
  obtain ⟨answer,ho,_⟩ := accelerated_solver_certificate G ha
  obtain ⟨p,hp,hw,hv⟩ := above_degree_returned_pair G ha answer hstrict
  exact ⟨answer,p,ho,hp,hw,hv⟩

theorem accelerated_solver_gamma_witness {n : Nat} (G : CompactInstance n) (ha : Active G)
    (hstrict : degreeBound G<WholeClass.gamma G) :
    ∃ (answer : IndexAnswer (family G) (base G)) (p : WholeClass.Pair G),
      (acceleratedSolver G ha).value.result=some answer ∧
      returnedPair G answer=some p ∧ WholeClass.WPlus G p ∧
      WholeClass.ratio G p=globalDensity G :=
  accelerated_solver_density_witness G ha (lt_of_lt_of_le hstrict (WholeClass.gamma_le_density G))

theorem accelerated_solver_degree_exit {n : Nat} (G : CompactInstance n) (ha : Active G)
    (bound : ∀ x∈positiveDomain (family G),
      ((family G).A x:ℝ)/((family G).B x:ℝ)≤realValue (base G))
    (hdegree : initialQuery (family G) (base G) (oracle G ha)=.degree bound) :
    (acceleratedSolver G ha).value.result=some (.degree bound) ∧
    (acceleratedSolver G ha).value.queries=[base G] := by
  rw [(accelerated_counted_refines G ha (concreteModel G ha)).1,
    (accelerated_counted_refines G ha (concreteModel G ha)).2.1]
  simp only [acceleratedUsing,acceleratedSolveWithFuel,acceleratedTrace,acceleratedQueriesWithFuel,hdegree]
  constructor <;> trivial

end Paper2Math.BlossomGraphCost
