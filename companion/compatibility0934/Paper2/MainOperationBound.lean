import Paper2.ExecutableDensityCost
import Paper2.OraclePolynomialBound

/-!
The complete executed arithmetic/comparison count in the manuscript's displayed
asymptotic form. All constants below are deliberately conservative; no claim of
practical sharpness is attached to them.
-/

namespace Paper2
namespace DensityRAM

private theorem composition_monomial_bound (n m k C : Nat)
    (hC : C ≤ 2800000*OracleRAM.exactAtomicFamilyCarrier n m*(n+4)^3*(m+n+4)^2) :
    4*BranchRAM.solverBudget (2*(n+m+2)*(k+1)+1) C
        (OracleRAM.scalarBudget n m (100*(n+4))) +
      4*GlobalCost.reconstructionBudget n m (100*(n+4))+60*n+90*m+160 ≤
      1000000000*(n+m+2)*(k+1)*OracleRAM.exactAtomicFamilyCarrier n m*
        (n+4)^3*(m+n+4)^2 := by
  have hc := Nat.mul_le_mul_left (4*(2*(n+m+2)*(k+1)+1+2))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hC)
      (7*OracleRAM.scalarBudget n m (100*(n+4))+160))
  unfold BranchRAM.solverBudget OracleRAM.scalarBudget GlobalCost.reconstructionBudget
    OracleRAM.exactAtomicFamilyCarrier at *
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at *
  grind

/-- The full measured solver, including reconstruction and the initial degree
cache, has the exact family factor and the support-logarithmic iteration factor. -/
theorem counted_density_solver_shifted_rate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      1000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+4)^3*(G.support.length+n+4)^2 := by
  have h := counted_density_solver_logarithmic_operations G ha
  have hc := OracleRAM.residual_oracle_budget_exact_family n G.support.length
  have hb := composition_monomial_bound n G.support.length
    (9*incidenceDimension G).log2 (OracleRAM.residualOracleBudget n G.support.length) hc
  unfold compositionBudget at h
  rw [strong_branch_fuel_formula] at h
  unfold incidenceDimension at h hb ⊢
  exact Nat.le_trans h hb

/-- Valid compact input has at least two vertices and one support record. -/
theorem compact_support_dimension_lower_bounds {n : Nat} (G : CompactInstance n) :
    2 ≤ n ∧ 1 ≤ G.support.length ∧ 4 ≤ incidenceDimension G := by
  cases he : G.support with
  | nil => exact False.elim (G.support_nonempty he)
  | cons e es =>
    have hu := e.u.isLt
    have hv := e.v.isLt
    have hord := e.oriented
    simp only [List.length_cons]
    unfold incidenceDimension
    rw [he]
    simp only [List.length_cons]
    omega

theorem shifted_graph_factors_le_manuscript (n m : Nat) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (n+4)^3*(m+n+4)^2 ≤ 72*(n+3)^3*(m+n)^2 := by
  have hn' : n+4 ≤ 2*(n+3) := by omega
  have hm' : m+n+4 ≤ 3*(m+n) := by omega
  have hp := Nat.mul_le_mul (Nat.pow_le_pow_left hn' 3) (Nat.pow_le_pow_left hm' 2)
  simp only [Nat.mul_pow] at hp
  grind

/-- The same bound with the graph factors exactly as displayed in the paper. -/
theorem counted_density_solver_graph_rate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      72000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+3)^3*(G.support.length+n)^2 := by
  have h := counted_density_solver_shifted_rate G ha
  have hd := compact_support_dimension_lower_bounds G
  have hg := shifted_graph_factors_le_manuscript n G.support.length hd.1 hd.2.1
  have hm := Nat.mul_le_mul_left
    (1000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
      OracleRAM.exactAtomicFamilyCarrier n G.support.length) hg
  grind

/-- Integer base-two logarithms suffice for the manuscript's M log M carrier. -/
theorem support_logarithmic_factor_bound (M : Nat) (hM : 2 ≤ M) :
    (M+1)*((9*M).log2+1) ≤ 12*M*M.log2 := by
  have hMn : M ≠ 0 := by omega
  have h9 : 9*M ≠ 0 := by omega
  have hlog : 1 ≤ M.log2 := (Nat.le_log2 hMn).mpr (by omega)
  have hpow : M < 2^(M.log2+1) := Nat.lt_log2_self
  have hlarge := Nat.mul_lt_mul_of_pos_left hpow (by decide : 0 < 16)
  have he : 16*2^(M.log2+1) = 2^(M.log2+5) := by
    have hx : M.log2+5 = (M.log2+1)+4 := by omega
    rw [hx,Nat.pow_add 2 (M.log2+1) 4]
    exact Nat.mul_comm _ _
  rw [he] at hlarge
  have h9pow : 9*M < 2^(M.log2+5) := by omega
  have h9log : (9*M).log2 < M.log2+5 := (Nat.log2_lt h9).mpr h9pow
  have hscale : (9*M).log2+1 ≤ 6*M.log2 := by omega
  have hdim : M+1 ≤ 2*M := by omega
  have hm := Nat.mul_le_mul hdim hscale
  grind

/-- The paper's displayed total-operation rate, with an absolute explicit
constant and the exact binomial atomic-family carrier. All costs are those of
the concrete implemented solver; no residual, flow or iteration bound is an
unproved hypothesis. Here `Nat.log2` is the integer base-two logarithm. -/
theorem counted_density_solver_manuscript_rate {n : Nat} (G : CompactInstance n)
    (ha : Active G) :
    (countedDensitySolver G ha).operations ≤
      864000000000*incidenceDimension G*(incidenceDimension G).log2*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+3)^3*(G.support.length+n)^2 := by
  have h := counted_density_solver_graph_rate G ha
  have hd := compact_support_dimension_lower_bounds G
  have hl := support_logarithmic_factor_bound (incidenceDimension G) (by omega)
  have hm := Nat.mul_le_mul_left
    (72000000000*OracleRAM.exactAtomicFamilyCarrier n G.support.length*
      (n+3)^3*(G.support.length+n)^2) hl
  grind

end DensityRAM
end Paper2
