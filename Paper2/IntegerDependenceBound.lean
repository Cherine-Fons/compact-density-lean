import Paper2.RationalRowBasis

/-! A bounded integer dependence bounds a nonnegative rational solution whenever
the coefficient rows have trivial joint kernel. This algebraic closure does not
assume a determinant, a Cramer formula, or an unproved inverse matrix. -/

namespace Paper2
namespace IntegerDependence

def integerDot {n : Nat} (a z : Fin n → Int) : Int :=
  ((List.finRange n).map (fun i => a i * z i)).sum

theorem integer_dot_cast {n : Nat} (a d : Fin n → Int) :
    (integerDot a d : Rat) = RationalBasis.dot (fun i => (a i : Rat)) (fun i => (d i : Rat)) := by
  have aux (xs : List (Fin n)) :
      (((xs.map (fun i => a i*d i)).sum : Int) : Rat) =
        (xs.map (fun i => (a i : Rat)*(d i : Rat))).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, Rat.intCast_add, Rat.intCast_mul, ih]
  exact aux (List.finRange n)

theorem rational_dot_add_smul {n : Nat} (a d x : Fin n → Rat) (t : Rat) :
    RationalBasis.dot a (fun i => d i+t*x i) =
      RationalBasis.dot a d + t*RationalBasis.dot a x := by
  have aux (xs : List (Fin n)) :
      (xs.map (fun i => a i*(d i+t*x i))).sum =
        (xs.map (fun i => a i*d i)).sum + t*(xs.map (fun i => a i*x i)).sum := by
    induction xs with
    | nil => simp; grind
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      grind
  exact aux (List.finRange n)

theorem integer_dependence_coordinates {n : Nat}
    (A : Fin n → Fin n → Int) (b : Fin n → Int) (x : Fin n → Rat)
    (hkernel : RationalBasis.JointKernelTrivial (fun j i => (A j i : Rat)) (List.finRange n))
    (hsolution : ∀ j, RationalBasis.dot (fun i => (A j i : Rat)) x = (b j : Rat))
    (d : Fin n → Int) (t : Int)
    (hdependence : ∀ j, integerDot (A j) d + b j*t = 0) :
    ∀ i, (d i : Rat)+(t : Rat)*x i = 0 := by
  have hz : (fun i => (d i : Rat)+(t : Rat)*x i) = (fun _ => 0) := by
    apply hkernel
    intro j _
    rw [rational_dot_add_smul, hsolution j, ← integer_dot_cast]
    have he := congrArg (fun z : Int => (z : Rat)) (hdependence j)
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_zero] at he
    grind
  intro i
  exact congrFun hz i

theorem dependence_scalar_nonzero {n : Nat}
    (d : Fin n → Int) (t : Int) (x : Fin n → Rat)
    (hnonzero : ¬ ((∀ i, d i = 0) ∧ t = 0))
    (hcoordinates : ∀ i, (d i : Rat)+(t : Rat)*x i = 0) : t ≠ 0 := by
  intro ht
  apply hnonzero
  refine ⟨?_, ht⟩
  intro i
  have hi := hcoordinates i
  simp only [ht, Rat.intCast_zero] at hi
  have hz : (d i : Rat) = 0 := by grind
  exact Rat.intCast_eq_zero_iff.mp hz

theorem scalar_solution_bound (d t : Int) (x : Rat) (K : Nat)
    (ht : t ≠ 0) (hx : 0 ≤ x) (hd : d.natAbs ≤ K)
    (heq : (d : Rat)+(t : Rat)*x = 0) : x ≤ (K : Rat) := by
  have hupper : d ≤ (K : Int) := by have h : d ≤ (d.natAbs : Int) := Int.le_natAbs; omega
  have hlower : -(K : Int) ≤ d := by
    have h : -d ≤ ((-d).natAbs : Int) := Int.le_natAbs
    rw [Int.natAbs_neg] at h
    omega
  by_cases hpos : 0 < t
  · have h1 : (1 : Int) ≤ t := by omega
    have hone : (1 : Rat) ≤ (t : Rat) := Rat.intCast_le_intCast.mpr h1
    have hmul := Rat.mul_le_mul_of_nonneg_right hone hx
    have hneg : (-d : Rat) ≤ (K : Rat) := by
      have hcast := Rat.intCast_le_intCast.mpr (show -d ≤ (K : Int) by omega)
      simpa only [Rat.intCast_neg, Rat.intCast_natCast] using hcast
    grind
  · have hneg : t ≤ -1 := by omega
    have hone : (1 : Rat) ≤ -(t : Rat) := by
      have hcast := Rat.intCast_le_intCast.mpr (show (1 : Int) ≤ -t by omega)
      simpa only [Rat.intCast_one, Rat.intCast_neg] using hcast
    have hmul := Rat.mul_le_mul_of_nonneg_right hone hx
    have hdcast : (d : Rat) ≤ (K : Rat) := by
      exact Rat.intCast_le_intCast.mpr hupper
    grind

/-- The final algebra step after constructing one bounded nonzero integer
dependence among the augmented matrix columns. -/
theorem bounded_solution_of_integer_dependence {n : Nat}
    (A : Fin n → Fin n → Int) (b : Fin n → Int) (x : Fin n → Rat)
    (hkernel : RationalBasis.JointKernelTrivial (fun j i => (A j i : Rat)) (List.finRange n))
    (hsolution : ∀ j, RationalBasis.dot (fun i => (A j i : Rat)) x = (b j : Rat))
    (hx : ∀ i, 0 ≤ x i) (d : Fin n → Int) (t : Int) (K : Nat)
    (hnonzero : ¬ ((∀ i, d i = 0) ∧ t = 0))
    (hd : ∀ i, (d i).natAbs ≤ K)
    (hdependence : ∀ j, integerDot (A j) d+b j*t = 0) :
    t ≠ 0 ∧ ∀ i, x i ≤ (K : Rat) := by
  have hc := integer_dependence_coordinates A b x hkernel hsolution d t hdependence
  have ht := dependence_scalar_nonzero d t x hnonzero hc
  exact ⟨ht, fun i => scalar_solution_bound (d i) t (x i) K ht (hx i) (hd i) (hc i)⟩

end IntegerDependence
end Paper2
