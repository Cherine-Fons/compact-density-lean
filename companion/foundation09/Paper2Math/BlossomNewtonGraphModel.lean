import Paper2Math.BlossomNewtonBits
import Paper2Math.FullIndexCertificate
import Paper2.WholeClassEncoding
import Paper2.WholeClassIndex
import Paper2.IndexDegreeSolver

/-!
Instantiation of the stored-pair Newton adapter on the actual compact graph.
The base point is the literal degree-maximizing vertex ratio. The fixed binary
dimension is n+2m+1. No domain enumeration is used to choose the base point.
-/
noncomputable section
namespace Paper2Math.BlossomGraph
open Paper2
open Paper2Math.BlossomNewton
open Paper2Math.WYZReal

def family {n : Nat} (G : CompactInstance n) : Family (WholeClass.Pair G) where
  domain := WholeClass.fullDomain G
  A := WholeClass.A G
  B := WholeClass.B G
  numerator_nonnegative := fun x _ => WholeClass.numerator_nonnegative G x
  denominator_nonnegative := fun x hx => WholeClass.odd_denominator_nonnegative G x
    ((WholeClass.mem_full_domain_iff G x).mp hx)
  trivial_zero := fun x hx hz => (WholeClass.zero_pair_numerator G x
    ⟨(WholeClass.mem_full_domain_iff G x).mp hx,hz⟩).1

theorem positive_domain {n : Nat} (G : CompactInstance n) :
    positiveDomain (family G) = WholeClass.positiveDomain G := rfl

theorem positive_member {n : Nat} (G : CompactInstance n) (p : WholeClass.Pair G) :
    p ∈ positiveDomain (family G) ↔ WholeClass.WPlus G p :=
  WholeClass.mem_positive_domain_iff G p

def degreeVertex {n : Nat} (G : CompactInstance n) : Fin n :=
  degreeWinnerFrom G (degreeRead (degreeVector G)) (degree_vector_correct G)

def base {n : Nat} (G : CompactInstance n) : StoredParameter where
  numerator := degreeRead (degreeVector G) (degreeVertex G)
  denominator := G.capacity (degreeVertex G)
  denominator_pos := G.capacity_pos (degreeVertex G)

theorem degree_vertex_attains {n : Nat} (G : CompactInstance n) :
    vertexDegreeRatio G (degreeVertex G) = degreeBound G :=
  degree_winner_from_value G _ (degree_vector_correct G)

theorem base_value {n : Nat} (G : CompactInstance n) :
    realValue (base G) = (degreeBound G : ℝ) := by
  rw [← degree_vertex_attains G]
  simp only [realValue,base,vertexDegreeRatio,Rat.cast_divInt,Int.cast_natCast,
    degree_vector_correct]

theorem base_height {n : Nat} (G : CompactInstance n) (ha : Active G) :
    parameterHeight (base G) ≤ totalMultiplicity G.support+1 := by
  have hd := vertex_degree_le_total G.support (degreeVertex G)
  have hf := ha (degreeVertex G)
  simp only [parameterHeight,base,degree_vector_correct,Int.natAbs_natCast]
  omega

theorem data_bound {n : Nat} (G : CompactInstance n) (ha : Active G) :
    DataBound (family G) (totalMultiplicity G.support) := by
  intro p hp
  have hw := (positive_member G p).mp hp
  exact ⟨(WholeClass.numerator_bound G p hw.1.2.1).2,(WholeClass.denominator_bound G ha p hw).2⟩

theorem real_binary_dot_int (cs : List Int) (xs : List Bool) :
    realBinaryDot (cs.map (fun z : Int => (z : ℝ))) xs = (binaryDot cs xs : ℝ) := by
  induction cs generalizing xs with
  | nil => simp only [List.map_nil,realBinaryDot,binaryDot,Int.cast_zero]
  | cons c cs ih =>
    cases xs with
    | nil => simp only [List.map_cons,realBinaryDot,binaryDot,Int.cast_zero]
    | cons x xs =>
      simp only [List.map_cons,realBinaryDot,binaryDot,Int.cast_add,Int.cast_mul,ih]
      cases x <;> simp [binaryCoordinateValue]

def coefficientsC {n : Nat} (G : CompactInstance n) : List ℝ :=
  ((WholeClass.coefficientsA G).map (fun z : Int => (z : ℝ))).map Neg.neg

def coefficientsH {n : Nat} (G : CompactInstance n) : List ℝ :=
  (WholeClass.coefficientsB G).map (fun z : Int => (z : ℝ))

theorem coefficients_c_length {n : Nat} (G : CompactInstance n) :
    (coefficientsC G).length = WholeClass.dimension G := by
  simpa [coefficientsC] using WholeClass.coefficients_a_length G

theorem coefficients_h_length {n : Nat} (G : CompactInstance n) :
    (coefficientsH G).length = WholeClass.dimension G := by
  simpa [coefficientsH] using WholeClass.coefficients_b_length G

theorem c_linear {n : Nat} (G : CompactInstance n) (p : WholeClass.Pair G) :
    realBinaryDot (coefficientsC G) (WholeClass.bits G p) = realC (family G) p := by
  rw [coefficientsC,real_binary_dot_neg,real_binary_dot_int,WholeClass.a_linear_form]
  rfl

theorem h_linear {n : Nat} (G : CompactInstance n) (p : WholeClass.Pair G) :
    realBinaryDot (coefficientsH G) (WholeClass.bits G p) = realH (family G) p := by
  rw [coefficientsH,real_binary_dot_int,WholeClass.b_linear_form]
  rfl

theorem pair_ratio_cast {n : Nat} (G : CompactInstance n) (p : WholeClass.Pair G) :
    (WholeClass.ratio G p : ℝ) = ((family G).A p : ℝ) / ((family G).B p : ℝ) := by
  simp only [WholeClass.ratio,Rat.cast_divInt,family]

theorem answer_value {n : Nat} (G : CompactInstance n)
    (answer : IndexAnswer (family G) (base G)) :
    answer.value (family G) (base G) = ((max (degreeBound G) (WholeClass.gamma G) : Rat) : ℝ) := by
  have hc := index_answer_characterization (family G) (base G) answer
  apply le_antisymm
  · apply (hc _).mpr
    constructor
    · rw [base_value]
      exact_mod_cast (le_max_left (degreeBound G) (WholeClass.gamma G))
    · intro p hp
      rw [← pair_ratio_cast]
      exact_mod_cast le_trans (WholeClass.gamma_dominates G p ((positive_member G p).mp hp))
        (le_max_right (degreeBound G) (WholeClass.gamma G))
  · have hu := (hc _).mp (le_refl (answer.value (family G) (base G)))
    rw [base_value] at hu
    rw [Rat.cast_max]
    apply max_le hu.1
    cases he : WholeClass.bestPair G with
    | none =>
      have hg : WholeClass.gamma G=0 := by simp [WholeClass.gamma,he]
      rw [hg,Rat.cast_zero]
      have hd : (0:ℝ) ≤ (degreeBound G : ℝ) := by
        exact_mod_cast degree_bound_nonnegative G
      exact le_trans hd hu.1
    | some p =>
      have hp := WholeClass.best_pair_positive G p he
      have hh := hu.2 p ((positive_member G p).mpr hp)
      have hg : WholeClass.gamma G = WholeClass.ratio G p := by simp [WholeClass.gamma,he]
      rw [hg,pair_ratio_cast]
      exact hh

theorem answer_is_fractional_index {n : Nat} (G : CompactInstance n) (ha : Active G)
    (answer : IndexAnswer (family G) (base G)) :
    IsRealFractionalIndex G.support G.capacity (answer.value (family G) (base G)) := by
  rw [answer_value,WholeClass.active_whole_class_index_envelope G ha]
  exact active_real_fractional_index_formula G ha

end Paper2Math.BlossomGraph
