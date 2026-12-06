import Paper2Math.OrdinaryMixture
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Cast.Order

/-!
Exact rational coefficients for rational points in a finite rational convex hull.
The proof selects an affinely independent support and solves its augmented
rational linear system; approximation is not substituted for exact attainment.
-/

noncomputable section
open scoped BigOperators Matrix

namespace Paper2Math
namespace RationalHull

variable {I J : Type*}

def realVector (v : I → ℚ) : I → ℝ := fun i => v i

def realMatrix (A : Matrix I J ℚ) : Matrix I J ℝ := fun i j => A i j

@[simp] theorem realVector_apply (v : I → ℚ) (i : I) : realVector v i = (v i : ℝ) := rfl
@[simp] theorem realMatrix_apply (A : Matrix I J ℚ) (i : I) (j : J) :
    realMatrix A i j = (A i j : ℝ) := rfl

theorem realVector_injective : Function.Injective (realVector (I := I)) := by
  intro x y h
  funext i
  exact Rat.cast_injective (congrFun h i)

@[simp] theorem realVector_mulVec [Fintype J] (A : Matrix I J ℚ) (v : J → ℚ) :
    realVector (A *ᵥ v) = realMatrix A *ᵥ realVector v := by
  ext i
  simp [realVector, realMatrix, Matrix.mulVec, dotProduct]

@[simp] theorem realMatrix_mul {K : Type*} [Fintype J]
    (A : Matrix I J ℚ) (B : Matrix J K ℚ) :
    realMatrix (A * B) = realMatrix A * realMatrix B := by
  ext i k
  simp [realMatrix, Matrix.mul_apply]

@[simp] theorem realMatrix_transpose (A : Matrix I J ℚ) :
    realMatrix Aᵀ = (realMatrix A)ᵀ := rfl

@[simp] theorem realMatrix_one [DecidableEq I] :
    realMatrix (1 : Matrix I I ℚ) = 1 := by
  ext i j
  by_cases h : i=j <;> simp [realMatrix, Matrix.one_apply, h]

/-- An injective rational matrix has rational coordinates for every rational
vector in its real column space. A rational Gram inverse gives the witness. -/
theorem rational_coordinates [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℚ) (b : I → ℚ) (p : J → ℝ)
    (hinj : Function.Injective (realMatrix A).mulVec)
    (hp : realMatrix A *ᵥ p = realVector b) :
    ∃ q : J → ℚ, realVector q = p := by
  let B : Matrix J J ℚ := Aᵀ * A
  have hgram : Function.Injective (realMatrix B).mulVec := by
    have hker : LinearMap.ker (realMatrix B).mulVecLin = ⊥ := by
      simp only [B, realMatrix_mul, realMatrix_transpose]
      rw [Matrix.ker_mulVecLin_transpose_mul_self]
      exact LinearMap.ker_eq_bot.mpr hinj
    exact LinearMap.ker_eq_bot.mp hker
  have hB : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro u v h
    apply realVector_injective
    apply hgram
    simpa only [← realVector_mulVec] using congrArg realVector h)
  have hleft : realMatrix B⁻¹ * realMatrix B = 1 := by
    rw [← realMatrix_mul, Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB),
      realMatrix_one]
  refine ⟨B⁻¹ *ᵥ (Aᵀ *ᵥ b), ?_⟩
  rw [realVector_mulVec, realVector_mulVec, realMatrix_transpose, ← hp,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc]
  change (realMatrix B⁻¹ * ((realMatrix A)ᵀ * realMatrix A)) *ᵥ p = p
  rw [← realMatrix_transpose, ← realMatrix_mul, hleft, Matrix.one_mulVec]


/-- Adding the constant coordinate one turns affine independence into an
injective matrix of coordinates. -/
def augmented (a : I → J → ℚ) : Matrix (Option J) I ℚ
  | none, _ => 1
  | some j, i => a i j

theorem augmented_injective [Fintype I] [DecidableEq I]
    (a : I → J → ℚ) (ha : AffineIndependent ℝ (fun i => realVector (a i))) :
    Function.Injective (realMatrix (augmented a)).mulVec := by
  intro u v huv
  have hs : (∑ i, u i) = ∑ i, v i := by
    simpa [Matrix.mulVec,dotProduct,augmented,realMatrix] using congrFun huv none
  have hsum : (∑ i, (u i-v i)) = 0 := by
    rw [Finset.sum_sub_distrib, hs, sub_self]
  have hvec : (∑ i, (u i-v i) • realVector (a i)) = 0 := by
    ext j
    have hh := congrFun huv (some j)
    simp [Matrix.mulVec,dotProduct,augmented,realMatrix,mul_comm] at hh
    simpa [Finset.sum_apply,realVector,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr hh
  have hz := (affineIndependent_iff_of_fintype ℝ (fun i => realVector (a i))).mp ha
    (fun i => u i-v i) hsum (by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum]
      exact hvec)
  funext i
  exact sub_eq_zero.mp (hz i)

/-- A real probability law on an affinely independent rational family,
with rational mean, has exactly rational weights. -/
theorem affineIndependent_rational_law [Fintype I] [DecidableEq I] [Fintype J]
    (a : I → J → ℚ) (x : J → ℚ)
    (ha : AffineIndependent ℝ (fun i => realVector (a i)))
    (p : I → ℝ) (hnon : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 1)
    (hmean : ∀ j, (∑ i, p i * (a i j : ℝ)) = (x j : ℝ)) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      ∀ j, (∑ i, q i * a i j) = x j := by
  let b : Option J → ℚ := fun j => match j with | none => 1 | some j => x j
  have he : realMatrix (augmented a) *ᵥ p = realVector b := by
    ext j
    cases j with
    | none => simpa [Matrix.mulVec,dotProduct,augmented,realMatrix,realVector,b] using hs
    | some j =>
      simpa [Matrix.mulVec,dotProduct,augmented,realMatrix,realVector,b,mul_comm] using hmean j
  obtain ⟨q,hq⟩ := rational_coordinates (augmented a) b p (augmented_injective a ha) he
  have hqc (i : I) : (q i : ℝ) = p i := congrFun hq i
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i
    have h : (0 : ℝ) ≤ (q i : ℝ) := by rw [hqc]; exact hnon i
    exact_mod_cast h
  · have h : ((∑ i, q i : ℚ) : ℝ) = 1 := by
      simpa only [Rat.cast_sum,hqc] using hs
    exact_mod_cast h
  · intro j
    have h : ((∑ i, q i * a i j : ℚ) : ℝ) = (x j : ℝ) := by
      simpa only [Rat.cast_sum,Rat.cast_mul,hqc] using hmean j
    exact_mod_cast h


/-- Exact rational convex-hull sufficiency for any finite rational family.
The real convex combination is reduced to an affinely independent support,
rationalized exactly, and pushed back to the original finite index type. -/
theorem rational_law_of_real_convex_hull [Fintype I] [DecidableEq I] [Fintype J]
    (a : I → J → ℚ) (x : J → ℚ)
    (hx : realVector x ∈ convexHull ℝ (Set.range (fun i => realVector (a i)))) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      ∀ j, (∑ i, q i * a i j) = x j := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨t, ht, hi, hxt⟩ := hx
  let pick : t → I := fun y => Classical.choose (ht y.property)
  have hpick (y : t) : realVector (a (pick y)) = (y : J → ℝ) :=
    Classical.choose_spec (ht y.property)
  let family : t → J → ℚ := fun y => a (pick y)
  have hat (y : t) (j : J) : (family y j : ℝ) = (y : J → ℝ) j := congrFun (hpick y) j
  have hai : AffineIndependent ℝ (fun y => realVector (family y)) := by
    have he : (fun y => realVector (family y)) = (fun y : t => (y : J → ℝ)) := by
      funext y
      exact hpick y
    rw [he]
    exact hi
  have hrange : Set.range (fun y : t => (y : J → ℝ)) = (↑t : Set (J → ℝ)) := by
    ext y
    simp
  rw [← hrange] at hxt
  obtain ⟨p, hnon, hs, hm⟩ := finite_convex_hull_law
    (fun y : t => (y : J → ℝ)) (realVector x) hxt
  have hm' : ∀ j, (∑ y, p y * (family y j : ℝ)) = (x j : ℝ) := by
    intro j
    simp_rw [hat]
    exact hm j
  obtain ⟨q, hqnon, hqs, hqm⟩ := affineIndependent_rational_law family x hai p hnon hs hm'
  let result : I → ℚ := fun i => ∑ y : t, if pick y=i then q y else 0
  refine ⟨result, ?_, ?_, ?_⟩
  · intro i
    exact Finset.sum_nonneg fun y _ => by split <;> simp [hqnon]
  · change (∑ i, ∑ y : t, if pick y=i then q y else 0) = 1
    rw [Finset.sum_comm]
    simpa using hqs
  · intro j
    calc
      (∑ i, result i * a i j) = ∑ y : t, ∑ i, (if pick y=i then q y else 0) * a i j := by
        simp only [result,Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = ∑ y : t, q y * family y j := by simp [ite_mul,family]
      _ = x j := hqm j

end RationalHull
end Paper2Math
