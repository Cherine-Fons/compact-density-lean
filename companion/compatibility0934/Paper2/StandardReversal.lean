import Paper2.StandardRunTrace
import Paper2.DKNVTernaryPotential

/-! Exact order reversal used in Appendix A's application of the standard
linear-fractional theorem. The fixed binary domain and both linear forms are
made explicit, and complete standard source-state sequences are transported. -/
namespace Paper2
namespace Fractional

def reversedNumerator (c h : α → Rat) (base : Rat) (x : α) : Rat := base*h x-c x

def Maximizes (D : List α) (a b : α → Rat) (δ : Rat) (x : α) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, residual a b δ y ≤ residual a b δ x

def MaximizingNonterminal (D : List α) (a b : α → Rat) (δ : Rat) (x : α) : Prop :=
  Maximizes D a b δ x ∧ 0 < residual a b δ x

inductive MaxStandardRun (D : List α) (a b : α → Rat) :
    Rat → List (StandardState α) → Prop
  | nil (δ) : MaxStandardRun D a b δ []
  | cons {δ x states} (nonterminal : MaximizingNonterminal D a b δ x)
      (tail : MaxStandardRun D a b (ratio a b x) states) :
      MaxStandardRun D a b δ ((δ,x) :: states)

theorem reversed_residual_identity (c h : α → Rat) (base current : Rat) (x : α) :
    residual (reversedNumerator c h base) h (base-current) x = -residual c h current x := by
  unfold reversedNumerator residual
  grind

theorem reversed_optimizer_iff (D : List α) (c h : α → Rat) (base current : Rat) (x : α) :
    Maximizes D (reversedNumerator c h base) h (base-current) x ↔ Minimizes D c h current x := by
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨hx,?_⟩
    intro y hy
    have he := hm y hy
    rw [reversed_residual_identity,reversed_residual_identity] at he
    grind
  · rintro ⟨hx,hm⟩
    refine ⟨hx,?_⟩
    intro y hy
    have he := hm y hy
    rw [reversed_residual_identity,reversed_residual_identity]
    grind

theorem reversed_nonterminal_iff (D : List α) (c h : α → Rat)
    (base current : Rat) (x : α) :
    MaximizingNonterminal D (reversedNumerator c h base) h (base-current) x ↔
      Nonterminal D c h current x := by
  unfold MaximizingNonterminal Nonterminal
  rw [reversed_optimizer_iff,reversed_residual_identity]
  grind

theorem reversed_ratio_update (c h : α → Rat) (base : Rat) (x : α) (hh : 0 < h x) :
    ratio (reversedNumerator c h base) h x = base-ratio c h x := by
  have hleft : ratio (reversedNumerator c h base) h x*h x = base*h x-c x :=
    ratio_mul (reversedNumerator c h base) h x hh
  have hright := ratio_mul c h x hh
  have he : ratio (reversedNumerator c h base) h x*h x = (base-ratio c h x)*h x := by grind
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right (c := h x) _ hh
    rw [he]
    grind
  · apply Rat.le_of_mul_le_mul_right (c := h x) _ hh
    rw [he]
    grind

theorem reversed_initial_positive (c h : α → Rat) (x₀ : α) (hh : 0 < h x₀) :
    reversedNumerator c h (ratio c h x₀+1) x₀ = h x₀ ∧
      0 < reversedNumerator c h (ratio c h x₀+1) x₀ := by
  have he := ratio_mul c h x₀ hh
  unfold reversedNumerator
  constructor <;> grind

theorem reversed_initial_parameter_zero (base : Rat) : base-base = 0 := by grind

/-- The two indexed sequences agree term by term under δ=base−current. -/
theorem standard_run_reversal (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (base current : Rat) (states : List (StandardState α))
    (hr : StandardRun D c h current states) :
    MaxStandardRun D (reversedNumerator c h base) h (base-current)
      (states.map (fun s => (base-s.1,s.2))) := by
  induction hr with
  | nil δ => exact .nil _
  | @cons δ x states hx ht ih =>
    have hm := (reversed_nonterminal_iff D c h base δ x).mpr hx
    have hv := reversed_ratio_update c h base x (hp x hx.1.1)
    rw [← hv] at ih
    exact .cons hm ih

end Fractional

/-- The fixed rational coefficient vector a=base h−c. The constant coordinate
already present in incidenceVector absorbs all branch constants. -/
def standardReversedCoefficients {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (base : Rat) : List Rat :=
  (DKNV.branchResidualWeights G j base).map (fun w => -w)

private theorem rational_binary_dot_neg (ws : List Rat) (bits : List Bool) :
    DKNV.rationalBinaryDot (ws.map (fun w => -w)) bits = -DKNV.rationalBinaryDot ws bits := by
  induction ws generalizing bits with
  | nil => simp [DKNV.rationalBinaryDot]
  | cons w ws ih =>
    cases bits with
    | nil => simp [DKNV.rationalBinaryDot]
    | cons b bs =>
      cases b <;> simp [DKNV.rationalBinaryDot,ih] <;> grind

theorem standard_reversed_coefficients_length {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (base : Rat) :
    (standardReversedCoefficients G j base).length = incidenceDimension G := by
  simp [standardReversedCoefficients,DKNV.branch_residual_weights_length]

theorem standard_reversed_incidence_linear_form {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (base : Rat) (U : Shore n) :
    DKNV.rationalBinaryDot (standardReversedCoefficients G j base) (incidenceVector G U).val =
      Fractional.reversedNumerator (rationalBranchC G j) (rationalBranchH G j) base U := by
  rw [standardReversedCoefficients,rational_binary_dot_neg,DKNV.branchResidualWeights,
    DKNV.rational_binary_residual_identity]
  · rw [branch_c_incidence_linear_form,branch_h_incidence_linear_form]
    unfold Fractional.reversedNumerator rationalBranchC rationalBranchH
    grind
  · rw [branch_c_coefficients_length,branch_h_coefficients_length]

/-- Every point of the fixed domain has positive denominator, and the shifted
initial shore gives a strictly positive numerator on the same binary domain. -/
theorem standard_branch_max_domain_hypotheses {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (U₀ : Shore n) (hU₀ : BranchDomain G j U₀) :
    let base := (initialStandardParameter G ha j U₀ hU₀).value
    (∀ x : FixedBinaryVector (incidenceDimension G), BranchBinaryDomain G j x →
      0 < (binaryDot (branchHCoefficients G j) x.val : Rat)) ∧
    ∃ x : FixedBinaryVector (incidenceDimension G), BranchBinaryDomain G j x ∧
      0 < DKNV.rationalBinaryDot (standardReversedCoefficients G j base) x.val := by
  dsimp only
  refine ⟨?_,incidenceVector G U₀,incidence_vector_in_branch_domain G j U₀ hU₀,?_⟩
  · intro x hx
    exact Rat.intCast_pos.mpr (branch_binary_denominator_pos G ha j x hx)
  · rw [standard_reversed_incidence_linear_form,initial_standard_parameter_value]
    rw [← fractional_branch_ratio_identity]
    exact (Fractional.reversed_initial_positive (rationalBranchC G j)
      (rationalBranchH G j) U₀
      (Rat.intCast_pos.mpr (branch_denominator_pos G ha j U₀ hU₀))).2


def standardBinaryMaxResidual {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (base δ : Rat) (x : FixedBinaryVector (incidenceDimension G)) : Rat :=
  DKNV.rationalBinaryDot (standardReversedCoefficients G j base) x.val -
    δ * (binaryDot (branchHCoefficients G j) x.val : Rat)

theorem standard_binary_residual_identity {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (base current : Rat) (U : Shore n) :
    standardBinaryMaxResidual G j base (base-current) (incidenceVector G U) =
      -Fractional.residual (rationalBranchC G j) (rationalBranchH G j) current U := by
  unfold standardBinaryMaxResidual
  rw [standard_reversed_incidence_linear_form,branch_h_incidence_linear_form]
  exact Fractional.reversed_residual_identity (rationalBranchC G j) (rationalBranchH G j)
    base current U

/-- The exact binary image preserves the residual oracle's entire maximizing
property, including arbitrary choices among tied optimal shores. -/
theorem standard_binary_optimizer_of_shore_minimizer {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (base current : Rat) (U : Shore n)
    (hm : Fractional.Minimizes (branchShores G j) (rationalBranchC G j)
      (rationalBranchH G j) current U) :
    BranchBinaryDomain G j (incidenceVector G U) ∧
      ∀ x : FixedBinaryVector (incidenceDimension G), BranchBinaryDomain G j x →
        standardBinaryMaxResidual G j base (base-current) x ≤
          standardBinaryMaxResidual G j base (base-current) (incidenceVector G U) := by
  refine ⟨incidence_vector_in_branch_domain G j U ((mem_branch_shores G j U).mp hm.1),?_⟩
  intro x hx
  obtain ⟨W,hW,rfl⟩ := hx
  rw [standard_binary_residual_identity,standard_binary_residual_identity]
  have he := hm.2 W ((mem_branch_shores G j W).mpr hW)
  grind

theorem standard_oracle_binary_maximizer (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (base : Rat) (p : StoredParameter) :
    let U := (certifiedBranchOracle engine G ha j hne p).val
    BranchBinaryDomain G j (incidenceVector G U) ∧
      ∀ x : FixedBinaryVector (incidenceDimension G), BranchBinaryDomain G j x →
        standardBinaryMaxResidual G j base (base-p.value) x ≤
          standardBinaryMaxResidual G j base (base-p.value) (incidenceVector G U) :=
  standard_binary_optimizer_of_shore_minimizer G j base p.value _
    (certified_branch_oracle_minimizes engine G ha j hne p)

end Paper2
