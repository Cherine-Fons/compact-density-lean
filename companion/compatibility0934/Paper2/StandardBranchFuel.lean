import Paper2.BranchFuelCost
import Paper2.MainOperationBound

/-!
Explicit support-dimensional fuel for Appendix A. The bilinear WYZ lift has
dimension 2M². All setup work below uses only support dimensions; it never
examines binary capacity magnitudes or enumerates the branch domain.
-/
namespace Paper2

def standardBranchFuel {n : Nat} (G : CompactInstance n) : Nat :=
  DKNV.twoStepDimensionBound (2*incidenceDimension G*incidenceDimension G)+2

theorem standard_branch_fuel_formula {n : Nat} (G : CompactInstance n) :
    standardBranchFuel G =
      2*(2*incidenceDimension G*incidenceDimension G+1)*
        ((18*incidenceDimension G*incidenceDimension G).log2+1)+2 := by
  unfold standardBranchFuel DKNV.twoStepDimensionBound DKNV.geometricDimensionBound
  have h : 9*(2*incidenceDimension G*incidenceDimension G) =
      18*incidenceDimension G*incidenceDimension G := by simp [← Nat.mul_assoc]
  rw [h]
  simp only [Nat.mul_assoc]

theorem bilinear_dimension_log_bound (M : Nat) (hM : 2 ≤ M) :
    (2*M*M).log2 ≤ 4*M.log2 := by
  have hm : M ≠ 0 := by omega
  have hd : 2*M*M ≠ 0 := Nat.ne_of_gt
    (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < M)) (by omega))
  have hl : 1 ≤ M.log2 := (Nat.le_log2 hm).mpr (by omega)
  have hp : M < 2^(M.log2+1) := Nat.lt_log2_self
  have hs : M*M < 2^(M.log2+1)*2^(M.log2+1) := by
    calc
      M*M < M*2^(M.log2+1) := Nat.mul_lt_mul_of_pos_left hp (by omega)
      _ ≤ 2^(M.log2+1)*2^(M.log2+1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hp)
  have ht := Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < 2)
  have he : 2*(2^(M.log2+1)*2^(M.log2+1)) = 2^(2*M.log2+3) := by
    rw [← Nat.pow_add]
    change 2^1 * 2^(M.log2+1+(M.log2+1)) = _
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [he] at ht
  have hb : (2*M*M).log2 < 2*M.log2+3 :=
    (Nat.log2_lt hd).mpr (by simpa only [Nat.mul_assoc] using ht)
  omega

theorem standard_dimension_fuel_rate (M : Nat) (hM : 2 ≤ M) :
    DKNV.twoStepDimensionBound (2*M*M)+4 ≤ 200*M*M*M.log2 := by
  have hd : 2 ≤ 2*M*M := by
    have hp : 1 ≤ M*M := Nat.mul_pos (by omega) (by omega)
    simpa only [Nat.mul_one,Nat.mul_assoc] using Nat.mul_le_mul_left 2 hp
  have hg := DensityRAM.support_logarithmic_factor_bound (2*M*M) hd
  have hl := bilinear_dimension_log_bound M hM
  have hm := Nat.mul_le_mul_left (24*(2*M*M)) hl
  have hlog : 1 ≤ M.log2 := (Nat.le_log2 (by omega : M ≠ 0)).mpr (by omega)
  have hpos : 1 ≤ M*M*M.log2 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hlog
  unfold DKNV.twoStepDimensionBound DKNV.geometricDimensionBound
  grind

theorem standard_branch_fuel_rate {n : Nat} (G : CompactInstance n) :
    standardBranchFuel G+2 ≤
      200*incidenceDimension G*incidenceDimension G*(incidenceDimension G).log2 := by
  have hd := DensityRAM.compact_support_dimension_lower_bounds G
  exact standard_dimension_fuel_rate _ (by omega)

theorem standard_branch_fuel_polynomial {n : Nat} (G : CompactInstance n) :
    standardBranchFuel G+2 ≤ 200*(incidenceDimension G)^3 := by
  have h := standard_branch_fuel_rate G
  have hm := Nat.mul_le_mul_left (200*incidenceDimension G*incidenceDimension G)
    (Nat.log2_le_self (incidenceDimension G))
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans h (by simpa only [Nat.mul_assoc] using hm)

namespace StandardRAM

def fuelCounted {n : Nat} (G : CompactInstance n) : Nat × Nat :=
  let size := BranchRAM.lengthCounted G.support
  let M := n+size.1+1
  let D := 2*M*M
  let lg := BranchRAM.log2Counted (9*D)
  (2*(D+1)*(lg.1+1)+2,size.2+lg.2+16)

theorem fuel_counted_value {n : Nat} (G : CompactInstance n) :
    (fuelCounted G).1 = standardBranchFuel G := by
  simp only [fuelCounted,BranchRAM.length_counted_value,BranchRAM.log2_counted_value,
    standardBranchFuel,DKNV.twoStepDimensionBound,DKNV.geometricDimensionBound,incidenceDimension,
    Nat.mul_assoc]

theorem fuel_counted_operations {n : Nat} (G : CompactInstance n) :
    (fuelCounted G).2 ≤ 40*(standardBranchFuel G+1) := by
  have hm : G.support.length ≤ incidenceDimension G := by unfold incidenceDimension; omega
  have hd : incidenceDimension G ≤ 2*incidenceDimension G*incidenceDimension G := by
    have hp : 1 ≤ incidenceDimension G := by unfold incidenceDimension; omega
    have ht := Nat.mul_le_mul_left (incidenceDimension G) hp
    have hs := Nat.le_mul_of_pos_left (incidenceDimension G*incidenceDimension G)
      (by decide : 0 < 2)
    simp only [Nat.mul_one,Nat.mul_assoc] at ht hs ⊢
    exact Nat.le_trans ht hs
  have hp : 1 ≤ (9*(2*incidenceDimension G*incidenceDimension G)).log2+1 := by omega
  have hlarge := Nat.mul_le_mul_left (2*(2*incidenceDimension G*incidenceDimension G+1)) hp
  have hdim : 1 ≤ 2*(2*incidenceDimension G*incidenceDimension G+1) := by omega
  have hlog := Nat.mul_le_mul_right
    ((9*(2*incidenceDimension G*incidenceDimension G)).log2+1) hdim
  simp only [Nat.mul_one,Nat.one_mul] at hlarge hlog
  simp only [fuelCounted,BranchRAM.length_counted_value,BranchRAM.length_counted_operations,
    BranchRAM.log2_counted_operations]
  change 2*G.support.length+1+
    (4*(9*(2*incidenceDimension G*incidenceDimension G)).log2+2)+16 ≤ _
  unfold standardBranchFuel DKNV.twoStepDimensionBound DKNV.geometricDimensionBound
  simp only [Nat.mul_assoc] at hlarge hlog hd ⊢
  omega

end StandardRAM
end Paper2
