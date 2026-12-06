import Paper2.StandardStrongSolver
import Paper2.StandardBranchRAM
import Paper2.StandardOracleBits
import Paper2.BranchSpecificOperationBound

/-!
The standard Appendix A implementation with the existing concrete parity-cut
and flow oracle. Its operation count retains the individual branch-family
factor and the M² log M iteration rate. Exact result and bit guarantees refer
to that same implementation and to its actual query trace.
-/
namespace Paper2
namespace StandardRAM

def concreteResidualModel {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    BranchRAM.ResidualModel G j where
  solve := fun p => OracleRAM.branchResidualCounted G j p.numerator p.denominator
  operationBound := 14400000*OracleRAM.branchFamilyCarrier n G.support.length j*
    (n+3)^3*(G.support.length+n)^2
  readBound := 100*(n+4)
  refines := fun p => OracleRAM.branch_residual_counted_value G j p.numerator p.denominator
  operations_le := fun p => OracleRAM.branch_residual_dimensional_family_rate
    G j p.numerator p.denominator
  reads_le := fun p U hU => OracleRAM.branch_residual_counted_lookup G j
    p.numerator p.denominator U hU

def solve {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    Option (StoredParameter × OracleRAM.CountedShore n) × Nat :=
  let fuel := fuelCounted G
  let answer := solveWithFuel G ha j (concreteResidualModel G j) fuel.1
  (answer.1,answer.2+fuel.2)

theorem solve_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    eraseResult (solve G ha j).1 = executableStandardBranchSolver G ha j := by
  simp only [solve,fuel_counted_value,executableStandardBranchSolver,strongStandardBranchSolver]
  exact solve_with_fuel_refines G ha j (concreteResidualModel G j) (standardBranchFuel G)

def operationBudget {n : Nat} (G : CompactInstance n) (j : DensityBranch) : Nat :=
  (standardBranchFuel G+2)*((concreteResidualModel G j).operationBound+
    5*OracleRAM.scalarBudget n G.support.length (100*(n+4))+80)

theorem solve_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    (solve G ha j).2 ≤ operationBudget G j := by
  have hs := solve_with_fuel_operations G ha j (concreteResidualModel G j) (standardBranchFuel G)
  have hf := fuel_counted_operations G
  simp only [solve,fuel_counted_value]
  unfold solverBudget at hs
  change (solveWithFuel G ha j (concreteResidualModel G j) (standardBranchFuel G)).2 ≤
    (standardBranchFuel G+2)*((concreteResidualModel G j).operationBound+
      5*OracleRAM.scalarBudget n G.support.length (100*(n+4))+40) at hs
  have he : operationBudget G j =
      (standardBranchFuel G+2)*((concreteResidualModel G j).operationBound+
        5*OracleRAM.scalarBudget n G.support.length (100*(n+4))+40)+
        40*(standardBranchFuel G+2) := by
    unfold operationBudget
    grind
  rw [he]
  omega

theorem branch_round_manuscript_bound (n m R : Nat) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hR : 1 ≤ R) :
    14400000*R*(n+3)^3*(m+n)^2+5*OracleRAM.scalarBudget n m (100*(n+4))+80 ≤
      100000000*R*(n+3)^3*(m+n)^2 := by
  let b := m+n
  let d := 100*(n+4)
  have hb : 1≤b := by dsimp [b]; omega
  have hnb : n≤b := by dsimp [b]; omega
  have hmb : m≤b := by dsimp [b]; omega
  have hd : d≤300*b := by dsimp [d,b]; omega
  have hbb : b≤b*b := by
    have hmul := Nat.mul_le_mul_left b hb
    simpa only [Nat.mul_one] using hmul
  have hfirst := Nat.mul_le_mul (show 2*n≤2*b by omega)
    (show d+8*m+7≤315*b by omega)
  have hfirst' : 2*n*(d+8*m+7)≤630*(b*b) := by
    calc
      _ ≤ (2*b)*(315*b) := hfirst
      _ = _ := by grind
  have hsecond := Nat.mul_le_mul hmb (show 2*d+8≤608*b by omega)
  have hsecond' : m*(2*d+8)≤608*(b*b) := by
    calc
      _ ≤ b*(608*b) := hsecond
      _ = _ := by grind
  have hsmall : 4*n+15≤19*(b*b) := by omega
  have hscalar : OracleRAM.scalarBudget n m (100*(n+4))≤1257*(b*b) := by
    change 2*n*(d+8*m+7)+m*(2*d+8)+4*n+15≤1257*(b*b)
    omega
  have hcube : 1≤(n+3)^3 := Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (Nat.pow_pos (by omega : 0<n+3)))
  have hbase : 1≤R*(n+3)^3 := by
    have hmul := Nat.mul_le_mul hR hcube
    simpa only [Nat.one_mul] using hmul
  have hfactor : b*b≤R*(n+3)^3*(b*b) := by
    have hmul := Nat.mul_le_mul_right (b*b) hbase
    simpa only [Nat.one_mul] using hmul
  have hscaled := Nat.mul_le_mul_left 1257 hfactor
  have hscalar' : OracleRAM.scalarBudget n m (100*(n+4))≤
      1257*(R*(n+3)^3*(b*b)) := Nat.le_trans hscalar hscaled
  have hpositive : 1≤R*(n+3)^3*(b*b) := by omega
  have hproduct : R*(n+3)^3*(m+n)^2=R*(n+3)^3*(b*b) := by
    simp only [Nat.pow_two,b]
  rw [show 14400000*R*(n+3)^3*(m+n)^2=
      14400000*(R*(n+3)^3*(b*b)) by rw [← hproduct]; grind]
  rw [show 100000000*R*(n+3)^3*(m+n)^2=
      100000000*(R*(n+3)^3*(b*b)) by rw [← hproduct]; grind]
  omega

theorem solve_manuscript_rate {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) :
    (solve G ha j).2 ≤
      20000000000*incidenceDimension G*incidenceDimension G*(incidenceDimension G).log2*
        OracleRAM.branchFamilyCarrier n G.support.length j*(n+3)^3*(G.support.length+n)^2 := by
  have hs := solve_operations G ha j
  have hf := standard_branch_fuel_rate G
  have hd := DensityRAM.compact_support_dimension_lower_bounds G
  have hr := branch_round_manuscript_bound n G.support.length
    (OracleRAM.branchFamilyCarrier n G.support.length j) hd.1 hd.2.1
    (OracleRAM.branch_family_carrier_bounds G j).2
  have hp := Nat.mul_le_mul hf hr
  unfold operationBudget concreteResidualModel at hs
  grind

theorem solve_none_iff {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    (solve G ha j).1 = none ↔ ¬ ∃ U, BranchDomain G j U := by
  have hs := solve_refines G ha j
  have he : (solve G ha j).1 = none ↔ eraseResult (solve G ha j).1 = none := by
    simp only [eraseResult,Option.map_eq_none_iff]
  rw [he,hs]
  exact executable_standard_branch_none_iff G ha j

theorem solve_some_correct {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (answer : StoredParameter × OracleRAM.CountedShore n)
    (hout : (solve G ha j).1 = some answer) :
    BranchDomain G j (OracleRAM.shoreValue answer.2) ∧
      answer.1.value = branchRatio G j (OracleRAM.shoreValue answer.2) ∧
      ∀ U, BranchDomain G j U → answer.1.value ≤ branchRatio G j U := by
  have hs := solve_refines G ha j
  rw [hout] at hs
  exact executable_standard_branch_correct G ha j _ hs.symm

theorem solve_some_output_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (answer : StoredParameter × OracleRAM.CountedShore n)
    (hout : (solve G ha j).1 = some answer) :
    signedBitLength answer.1.numerator ≤ multiplicityInputBits G.support+5 ∧
      magnitudeBitLength (answer.1.denominator : Int) ≤ multiplicityInputBits G.support+4 := by
  have hs := solve_refines G ha j
  rw [hout] at hs
  exact standard_branch_output_parameter_bits executableCutEngine G ha j
    (standardBranchFuel G) _ hs.symm

/-- A single certificate for the exact counted standard solver. Empty output
means precisely an empty domain; every successful output is an attained minimum.
All oracle, flow, iteration, and operation premises are discharged. -/
theorem complete_certificate {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) :
    ((solve G ha j).1 = none ↔ ¬ ∃ U, BranchDomain G j U) ∧
    (∀ answer, (solve G ha j).1 = some answer →
      BranchDomain G j (OracleRAM.shoreValue answer.2) ∧
      answer.1.value = branchRatio G j (OracleRAM.shoreValue answer.2) ∧
      (∀ U, BranchDomain G j U → answer.1.value ≤ branchRatio G j U) ∧
      signedBitLength answer.1.numerator ≤ multiplicityInputBits G.support+5 ∧
      magnitudeBitLength (answer.1.denominator : Int) ≤ multiplicityInputBits G.support+4) ∧
    (solve G ha j).2 ≤
      20000000000*incidenceDimension G*incidenceDimension G*(incidenceDimension G).log2*
        OracleRAM.branchFamilyCarrier n G.support.length j*(n+3)^3*(G.support.length+n)^2 := by
  refine ⟨solve_none_iff G ha j,?_,solve_manuscript_rate G ha j⟩
  intro answer hout
  have hc := solve_some_correct G ha j answer hout
  have hb := solve_some_output_bits G ha j answer hout
  exact ⟨hc.1,hc.2.1,hc.2.2,hb⟩

end StandardRAM
end Paper2
