import Paper2Math.MatchingPolytopeClosure
import Paper2Math.RationalConvexHull
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-!
Exact rational matching-mixture sufficiency and unconditional certificates for
the original rational index semantics. Together with the real certificates,
these close the rational/real interpretation without an attainment premise.
-/

noncomputable section
open scoped BigOperators
namespace Paper2Math
open Paper2

/-- A finite list sum is precisely the sum over its finite position type. -/
theorem sum_list_positions {A B : Type*} [AddCommMonoid B]
    (xs : List A) (f : A → B) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  simp

/-- Every actual real matching mixture with rational marginals has an actual
rational matching mixture with exactly the same marginals. -/
theorem real_matching_mixture_rationalization {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (x : GraphCopy es → Rat)
    (w : RealFractionalColoringWeights es)
    (hw : IsRealMatchingMixture es f (fun c => (x c : ℝ)) w) :
    InMatchingConvexHull es f x := by
  classical
  let a : Fin w.length → GraphCopy es → Rat := fun i c => if (w.get i).1 c then 1 else 0
  let p : Fin w.length → ℝ := fun i => (w.get i).2
  have hp0 (i : Fin w.length) : 0 ≤ p i := (hw.1 _ (List.get_mem w i)).1
  have hmatch (i : Fin w.length) : IsFMatching es f (w.get i).1 :=
    (hw.1 _ (List.get_mem w i)).2
  have hp1 : (∑ i, p i) = 1 := by
    dsimp only [p]
    rw [sum_list_positions]
    exact hw.2.1
  have hmean : (∑ i, p i • RationalHull.realVector (a i)) = RationalHull.realVector x := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ i, p i * RationalHull.realVector (a i) c) = (x c : ℝ)
    have he (i : Fin w.length) : p i * RationalHull.realVector (a i) c =
        if (w.get i).1 c then (w.get i).2 else 0 := by
      by_cases h : (w.get i).1 c = true
      · simp only [p,a,RationalHull.realVector,ite_eq_left h,Rat.cast_one,mul_one]
      · simp only [p,a,RationalHull.realVector,ite_eq_right h,Rat.cast_zero,mul_zero]
    simp_rw [he]
    rw [sum_list_positions w (fun r => if r.1 c then r.2 else 0)]
    exact hw.2.2 c
  have hc : RationalHull.realVector x ∈
      convexHull ℝ (Set.range (fun i => RationalHull.realVector (a i))) := by
    have h := (convex_convexHull ℝ (Set.range (fun i => RationalHull.realVector (a i)))).sum_mem
      (fun i _ => hp0 i) hp1
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
    rwa [hmean] at h
  obtain ⟨q,hq0,hq1,hqm⟩ := RationalHull.rational_law_of_real_convex_hull a x hc
  let result : FractionalColoringWeights es := Finset.univ.toList.map
    (fun i : Fin w.length => ((w.get i).1,q i))
  refine ⟨result, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨hq0 i,hmatch i⟩
  · change ((Finset.univ.toList.map fun i : Fin w.length => ((w.get i).1,q i)).map
      Prod.snd).sum = 1
    rw [List.map_map]
    change (Finset.univ.toList.map q).sum = 1
    rw [univ_list_sum]
    exact hq1
  · intro c
    change ((Finset.univ.toList.map fun i : Fin w.length => ((w.get i).1,q i)).map
      (fun r => if r.1 c then r.2 else 0)).sum = x c
    rw [List.map_map]
    change (Finset.univ.toList.map fun i : Fin w.length =>
      if (w.get i).1 c then q i else 0).sum = x c
    rw [univ_list_sum]
    simpa [a,mul_ite] using hqm c

/-- The original rational matching-polytope premise is fully discharged. -/
theorem matching_polytope_rational_sufficiency {n : Nat} (G : CompactInstance n) :
    MatchingPolytopeSufficiency G := by
  intro x hx
  obtain ⟨w,hw⟩ := matching_polytope_rational_point_real_sufficiency G x hx
  exact real_matching_mixture_rationalization G.support G.capacity x w hw

/-- Unconditional exact rational-index optimality for the active solver. -/
theorem executable_index_solver_is_rational_fractional_index {n : Nat}
    (G : CompactInstance n) (ha : Active G) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (executableIndexSolver G ha).value) :=
  executable_index_solver_of_matching_polytope G ha (matching_polytope_rational_sufficiency G)

/-- Unconditional exact rational-index optimality for arbitrary positive
capacities, including edgeless inputs and isolated vertices. -/
theorem general_capacity_index_solver_is_rational_fractional_index {n : Nat}
    (G : CapacityInput n) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G))) :=
  general_index_of_matching_polytope G (fun P _ => matching_polytope_rational_sufficiency P.graph)

/-- The counted implementation attains the original rational covering optimum. -/
theorem general_index_ram_is_rational_fractional_index {n : Nat} (G : CapacityInput n) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value)) :=
  GeneralIndexRAM.solve_index_of_matching_polytope G
    (fun P _ => matching_polytope_rational_sufficiency P.graph)

/-- The two attained-index semantics agree at every rational candidate. -/
theorem general_rational_real_index_iff {n : Nat} (G : CapacityInput n) (t : Rat) :
    IsFractionalIndex G.support G.capacity t ↔
      IsRealFractionalIndex G.support G.capacity (t : ℝ) := by
  constructor
  · exact rational_fractional_index_is_real G.support G.capacity t
  · intro ht
    have he := real_fractional_index_unique G.support G.capacity _ _
      (general_index_ram_is_real_fractional_index G) ht
    have hq : densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value)=t :=
      Rat.cast_injective he
    rw [← hq]
    exact general_index_ram_is_rational_fractional_index G

/-- Both genuine attained covering programs certify the exact same literal
numerator/denominator returned by the actual counted solver. -/
theorem general_index_ram_rational_and_real_certificate {n : Nat} (G : CapacityInput n) :
    IsFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value)) ∧
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) : ℝ) :=
  ⟨general_index_ram_is_rational_fractional_index G,general_index_ram_is_real_fractional_index G⟩

end Paper2Math
