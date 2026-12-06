import Paper2.IndexFormulaSolver
import Paper2.MainOperationBound

/-! Support-dimensional cost envelopes for the exact degree/density formula.
They transfer through a preprocessing step that deletes vertices and retains
support records. Index interpretation is a separate mathematical obligation. -/
namespace Paper2

def indexArithmeticEnvelope (n m : Nat) : Nat :=
  864000000000*(n+m+1)*(n+m+1).log2*OracleRAM.exactAtomicFamilyCarrier n m*
    (n+3)^3*(m+n)^2+24*(n+m+1)

def indexPolynomialEnvelope (n m : Nat) : Nat :=
  864000000000*(n+m+1)^2*(1+2*m*n+n+n*n*n+2*m)*(n+3)^3*(m+n)^2+
    24*(n+m+1)

theorem index_arithmetic_envelope_mono {k n m : Nat} (h : k≤n) :
    indexArithmeticEnvelope k m≤indexArithmeticEnvelope n m := by
  have hM : k+m+1≤n+m+1 := by omega
  have hlog := log2_monotone_of_le hM
  have hb := binomial_mono h 3
  have hr : OracleRAM.exactAtomicFamilyCarrier k m≤OracleRAM.exactAtomicFamilyCarrier n m := by
    have hm := Nat.mul_le_mul_left (2*m) h
    unfold OracleRAM.exactAtomicFamilyCarrier
    omega
  have hp := Nat.pow_le_pow_left (show k+3≤n+3 by omega) 3
  have hq := Nat.pow_le_pow_left (show m+k≤m+n by omega) 2
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 864000000000 hM) hlog
  have h2 := Nat.mul_le_mul h1 hr
  have h3 := Nat.mul_le_mul h2 hp
  have h4 := Nat.mul_le_mul h3 hq
  have h5 := Nat.mul_le_mul_left 24 hM
  exact Nat.add_le_add h4 h5

theorem index_arithmetic_envelope_polynomial (n m : Nat) :
    indexArithmeticEnvelope n m≤indexPolynomialEnvelope n m := by
  have hl := Nat.log2_le_self (n+m+1)
  have hb := binomial_three_le_cube n
  have hr : OracleRAM.exactAtomicFamilyCarrier n m≤1+2*m*n+n+n*n*n+2*m := by
    unfold OracleRAM.exactAtomicFamilyCarrier
    omega
  have h1 := Nat.mul_le_mul_left (864000000000*(n+m+1)) hl
  have h2 := Nat.mul_le_mul h1 hr
  have h3 := Nat.mul_le_mul_right ((n+3)^3) h2
  have h4 := Nat.mul_le_mul_right ((m+n)^2) h3
  have h5 := Nat.add_le_add_right h4 (24*(n+m+1))
  simpa only [indexArithmeticEnvelope,indexPolynomialEnvelope,Nat.pow_two,Nat.mul_assoc] using h5

theorem index_solver_manuscript_rate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (IndexRAM.solve G ha).operations≤indexArithmeticEnvelope n G.support.length := by
  have hi := IndexRAM.solve_extra_operations G ha
  have hd := DensityRAM.counted_density_solver_manuscript_rate G ha
  unfold indexArithmeticEnvelope
  unfold incidenceDimension at hd
  omega

theorem index_solver_polynomial_envelope {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (IndexRAM.solve G ha).operations≤indexPolynomialEnvelope n G.support.length :=
  Nat.le_trans (index_solver_manuscript_rate G ha)
    (index_arithmetic_envelope_polynomial n G.support.length)

/-- Deleting isolates cannot increase the original support-dimensional cost
envelope; no multiplicity or capacity magnitude appears in this comparison. -/
theorem index_solver_original_dimension_bound {k n : Nat} (G : CompactInstance k)
    (ha : Active G) (hkn : k≤n) :
    (IndexRAM.solve G ha).operations≤indexArithmeticEnvelope n G.support.length :=
  Nat.le_trans (index_solver_manuscript_rate G ha) (index_arithmetic_envelope_mono hkn)

end Paper2
