import Paper2.DKNVPotential
import Paper2.BinaryIncidence

/-!
The selected-minimizer potential has the exact signed-binary (hence ternary)
dot-product representation needed by the geometric-sum lemma. The coefficient
vector is fixed at the optimum parameter; it does not change with the iterate.
-/

namespace Paper2
namespace DKNV

def rationalBinaryDot : List Rat → List Bool → Rat
  | a :: as, b :: bs => (if b then a else 0) + rationalBinaryDot as bs
  | _, _ => 0

def ternaryDot : List Rat → List Int → Rat
  | a :: as, b :: bs => a * (b : Rat) + ternaryDot as bs
  | _, _ => 0

def signAdjustedBit (w : Rat) (b : Bool) : Int :=
  if b then (if w < 0 then -1 else 1) else 0

def signAdjustedVector : List Rat → List Bool → List Int
  | w :: ws, b :: bs => signAdjustedBit w b :: signAdjustedVector ws bs
  | _, _ => []

def residualCoefficients (cs hs : List Int) (ρ : Rat) : List Rat :=
  List.zipWith (fun (c h : Int) => (c : Rat) - ρ * (h : Rat)) cs hs

theorem sign_adjusted_bit_ternary (w : Rat) (b : Bool) :
    signAdjustedBit w b = -1 ∨ signAdjustedBit w b = 0 ∨ signAdjustedBit w b = 1 := by
  cases b <;> by_cases hw : w < 0 <;> simp [signAdjustedBit, hw]

theorem sign_adjusted_bit_natAbs_le_one (w : Rat) (b : Bool) :
    (signAdjustedBit w b).natAbs ≤ 1 := by
  cases b <;> by_cases hw : w < 0 <;> simp [signAdjustedBit, hw]

theorem sign_adjusted_bit_product (w : Rat) (b : Bool) :
    w.abs * (signAdjustedBit w b : Rat) = (if b then w else 0) := by
  cases b with
  | false => simp [signAdjustedBit]
  | true =>
    by_cases hw : w < 0
    · simp [signAdjustedBit, hw, Rat.abs_of_nonpos (Rat.le_of_lt hw)]
      grind
    · have hw' : 0 ≤ w := by grind
      simp [signAdjustedBit, hw, Rat.abs_of_nonneg hw']

/-- Exact absorption of coefficient signs into ternary coordinates. -/
theorem sign_adjusted_dot_identity (ws : List Rat) (bits : List Bool) :
    ternaryDot (ws.map Rat.abs) (signAdjustedVector ws bits) = rationalBinaryDot ws bits := by
  induction ws generalizing bits with
  | nil => simp [signAdjustedVector, ternaryDot, rationalBinaryDot]
  | cons w ws ih =>
    cases bits with
    | nil => simp [signAdjustedVector, ternaryDot, rationalBinaryDot]
    | cons b bs =>
      simp only [List.map_cons, signAdjustedVector, ternaryDot, sign_adjusted_bit_product,
        ih, rationalBinaryDot]

theorem sign_adjusted_vector_length (ws : List Rat) (bits : List Bool)
    (hlen : ws.length = bits.length) : (signAdjustedVector ws bits).length = bits.length := by
  induction ws generalizing bits with
  | nil =>
    have he : bits = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst bits
    rfl
  | cons w ws ih =>
    cases bits with
    | nil => simp at hlen
    | cons b bs =>
      have ht : ws.length = bs.length := by simpa using hlen
      simp [signAdjustedVector, ih bs ht]

theorem sign_adjusted_vector_ternary (ws : List Rat) (bits : List Bool) :
    ∀ z ∈ signAdjustedVector ws bits, z = -1 ∨ z = 0 ∨ z = 1 := by
  induction ws generalizing bits with
  | nil => simp [signAdjustedVector]
  | cons w ws ih =>
    cases bits with
    | nil => simp [signAdjustedVector]
    | cons b bs =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact sign_adjusted_bit_ternary w b
      · exact ih bs z hz

theorem sign_adjusted_vector_norm_le_length (ws : List Rat) (bits : List Bool) :
    ((signAdjustedVector ws bits).map Int.natAbs).sum ≤ bits.length := by
  induction ws generalizing bits with
  | nil => simp [signAdjustedVector]
  | cons w ws ih =>
    cases bits with
    | nil => simp [signAdjustedVector]
    | cons b bs =>
      have hb := sign_adjusted_bit_natAbs_le_one w b
      have ht := ih bs
      simp only [signAdjustedVector, List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem absolute_weights_nonnegative (ws : List Rat) :
    ∀ w ∈ ws.map Rat.abs, 0 ≤ w := by
  intro w hw
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
  exact Rat.abs_nonneg

theorem residual_coefficients_length (cs hs : List Int) (ρ : Rat)
    (hlen : cs.length = hs.length) : (residualCoefficients cs hs ρ).length = cs.length := by
  simp [residualCoefficients, hlen]

/-- Casting the two integer linear forms commutes with subtraction at the root. -/
theorem rational_binary_residual_identity (cs hs : List Int) (ρ : Rat) (bits : List Bool)
    (hlen : cs.length = hs.length) :
    rationalBinaryDot (residualCoefficients cs hs ρ) bits =
      (binaryDot cs bits : Rat) - ρ * (binaryDot hs bits : Rat) := by
  induction cs generalizing hs bits with
  | nil =>
    have he : hs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hs
    simp [residualCoefficients, rationalBinaryDot, binaryDot]
    grind
  | cons c cs ih =>
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      have ht : cs.length = hs.length := by simpa using hlen
      cases bits with
      | nil => simp [rationalBinaryDot, binaryDot]; grind
      | cons b bs =>
        have htail := ih hs bs ht
        cases b <;> simp [residualCoefficients, rationalBinaryDot, binaryDot,
          binaryCoordinateValue] at * <;> grind

/-- One fixed coefficient vector for every selected branch potential at a given root. -/
def branchResidualWeights {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (ρ : Rat) : List Rat := residualCoefficients (branchCCoefficients G j) (branchHCoefficients G j) ρ

def branchPotentialVector {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (ρ : Rat) (U : Shore n) : List Int := signAdjustedVector (branchResidualWeights G j ρ)
      (incidenceVector G U).val

def branchPotentialWeights {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (ρ : Rat) : List Rat := (branchResidualWeights G j ρ).map Rat.abs

theorem branch_residual_weights_length {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (ρ : Rat) :
    (branchResidualWeights G j ρ).length = incidenceDimension G := by
  rw [branchResidualWeights, residual_coefficients_length]
  · exact branch_c_coefficients_length G j
  · rw [branch_c_coefficients_length, branch_h_coefficients_length]

theorem branch_potential_weights_length {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (ρ : Rat) :
    (branchPotentialWeights G j ρ).length = incidenceDimension G := by
  simp [branchPotentialWeights, branch_residual_weights_length]

theorem branch_potential_weights_nonnegative {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (ρ : Rat) :
    ∀ w ∈ branchPotentialWeights G j ρ, 0 ≤ w :=
  absolute_weights_nonnegative (branchResidualWeights G j ρ)

theorem branch_potential_vector_length {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (ρ : Rat) (U : Shore n) :
    (branchPotentialVector G j ρ U).length = incidenceDimension G := by
  rw [branchPotentialVector, sign_adjusted_vector_length]
  · exact (incidenceVector G U).property
  · rw [branch_residual_weights_length, (incidenceVector G U).property]

theorem branch_potential_vector_ternary {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (ρ : Rat) (U : Shore n) :
    ∀ z ∈ branchPotentialVector G j ρ U, z = -1 ∨ z = 0 ∨ z = 1 :=
  sign_adjusted_vector_ternary (branchResidualWeights G j ρ) (incidenceVector G U).val

theorem branch_potential_vector_norm_le_dimension {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (ρ : Rat) (U : Shore n) :
    ((branchPotentialVector G j ρ U).map Int.natAbs).sum ≤ incidenceDimension G := by
  have h := sign_adjusted_vector_norm_le_length (branchResidualWeights G j ρ) (incidenceVector G U).val
  simpa only [branchPotentialVector, (incidenceVector G U).property] using h

/-- The actual branch potential is the fixed nonnegative-weight ternary dot product. -/
theorem branch_potential_ternary_identity {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (ρ : Rat) (U : Shore n) :
    ternaryDot (branchPotentialWeights G j ρ) (branchPotentialVector G j ρ U) =
      potential (fun W => (branchC G j W : Rat)) (fun W => (branchH G j W : Rat)) ρ U := by
  rw [branchPotentialWeights, branchPotentialVector, sign_adjusted_dot_identity]
  rw [branchResidualWeights, rational_binary_residual_identity]
  · rw [branch_c_incidence_linear_form, branch_h_incidence_linear_form]
    rfl
  · rw [branch_c_coefficients_length, branch_h_coefficients_length]

end DKNV
end Paper2
