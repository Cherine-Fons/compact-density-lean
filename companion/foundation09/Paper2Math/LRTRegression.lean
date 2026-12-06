import Paper2Math.LRTWholeClassBridge

/-! Kernel-proved regression statements. These do not claim native execution
of the noncomputable Mathlib solver. Small finite structural checks use `decide`
inside the kernel; the solver conclusions follow from its proved interface. -/
namespace Paper2Math.LRTRegression
open Paper2 Paper2.WholeClass
open scoped Rat

def edgeFour : CompactInstance 2 where
  support := [⟨0,1,by decide,4,by decide⟩]
  support_nonempty := by simp
  support_simple := by simp
  capacity := fun _ => 2
  capacity_pos := by decide

theorem edge_four_no_pair : ¬∃ p, OddPair edgeFour p := by
  unfold OddPair BoundarySelected shoreNonempty
  decide

theorem edge_four_solver_none (mu nu : Int) :
    LRTWholeClass.solve edgeFour mu nu = none :=
  (LRTWholeClass.solve_none_iff edgeFour mu nu).mpr edge_four_no_pair

def triangle : CompactInstance 3 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨0,2,by decide,1,by decide⟩,
    ⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := by decide

def triangleAll : Pair triangle := (fun _ => true,fun _ => false)

theorem triangle_active : Active triangle := by unfold Active; decide

theorem triangle_all_odd : OddPair triangle triangleAll := by
  unfold OddPair BoundarySelected shoreNonempty
  decide

theorem triangle_all_residual : 2*B triangle triangleAll-A triangle triangleAll = -2 := by decide

theorem triangle_residual_lower : ∀ p, OddPair triangle p → -2 ≤ 2*B triangle p-A triangle p := by
  unfold OddPair BoundarySelected shoreNonempty
  decide

theorem triangle_solver_residual (p : Pair triangle)
    (hp : LRTWholeClass.solve triangle 2 1 = some p) :
    2*B triangle p-A triangle p = -2 := by
  have hd : degreeBound triangle ≤ 2 /. 1 := by decide
  have hc := LRTWholeClass.solve_correct triangle triangle_active 2 1 (by decide) hd p hp
  have hl := triangle_residual_lower p hc.1
  have hu := hc.2 triangleAll triangle_all_odd
  simp only [one_mul] at hu
  rw [triangle_all_residual] at hu
  omega

def cycleUnion : CompactInstance 12 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨1,2,by decide,1,by decide⟩,
    ⟨2,3,by decide,1,by decide⟩,⟨3,4,by decide,1,by decide⟩,
    ⟨4,5,by decide,1,by decide⟩,⟨5,6,by decide,1,by decide⟩,
    ⟨0,6,by decide,1,by decide⟩,⟨7,8,by decide,1,by decide⟩,
    ⟨8,9,by decide,1,by decide⟩,⟨9,10,by decide,1,by decide⟩,
    ⟨10,11,by decide,1,by decide⟩,⟨7,11,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := by decide

def seven : Pair cycleUnion := (fun v => decide (v.val < 7),fun _ => false)
def five : Pair cycleUnion := (fun v => decide (7 ≤ v.val),fun _ => false)
def trivialPair : Pair cycleUnion := (fun v => decide (v.val = 0),fun _ => false)

theorem cycle_union_active : Active cycleUnion := by unfold Active; decide
theorem cycle_union_degree : degreeBound cycleUnion = 2 := by decide
theorem seven_odd : OddPair cycleUnion seven := by
  unfold OddPair BoundarySelected shoreNonempty
  decide
theorem five_positive : WPlus cycleUnion five := by
  unfold WPlus OddPair BoundarySelected shoreNonempty
  decide
theorem trivial_pair_zero : WZero cycleUnion trivialPair := by
  unfold WZero OddPair BoundarySelected shoreNonempty
  decide
theorem seven_values : A cycleUnion seven = 14 ∧ B cycleUnion seven = 6 := by decide
theorem five_values : A cycleUnion five = 10 ∧ B cycleUnion five = 4 := by decide
theorem trivial_pair_values : A cycleUnion trivialPair = 0 ∧ B cycleUnion trivialPair = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cycle_union_structure : ∀ U : Shore 12,
    internalMultiplicity cycleUnion.support U ≤ shoreCapacity cycleUnion U ∧
    (shoreNonempty U → 4*internalMultiplicity cycleUnion.support U+5 ≤ 5*shoreCapacity cycleUnion U) := by
  unfold shoreNonempty
  decide

theorem cycle_union_residual_two_lower (p : Pair cycleUnion) :
    -2 ≤ 2*B cycleUnion p-A cycleUnion p := by
  have h := (cycle_union_structure p.1).1
  unfold A B
  omega

theorem cycle_union_residual_optimum_nonnegative (p : Pair cycleUnion)
    (hp : OddPair cycleUnion p) : 0 ≤ 5*B cycleUnion p-2*A cycleUnion p := by
  have h := (cycle_union_structure p.1).2 hp.1
  unfold A B
  omega

theorem cycle_union_gamma : gamma cycleUnion = 5 /. 2 := by
  obtain ⟨p,hp,hr⟩ := gamma_attained cycleUnion ⟨five,five_positive⟩
  have hlow := gamma_dominates cycleUnion five five_positive
  have hf : ratio cycleUnion five = 5 /. 2 := by decide
  rw [hf] at hlow
  have hres := cycle_union_residual_optimum_nonnegative p hp.1
  have hup : ratio cycleUnion p ≤ 5 /. 2 := by
    apply (positive_fractions_le_iff (A cycleUnion p) 5 (B cycleUnion p) 2 hp.2 (by decide)).mpr
    omega
  rw [hr] at hup
  exact Rat.le_antisymm hup hlow

theorem reflected_query_raw_nonnegative (p : Pair cycleUnion) (hp : OddPair cycleUnion p) :
    0 ≤ 8*B cycleUnion p-3*A cycleUnion p := by
  have h := cycle_union_residual_optimum_nonnegative p hp
  have hb := odd_denominator_nonnegative cycleUnion p hp
  omega

theorem reflected_query_solver_zero (p : Pair cycleUnion)
    (hp : LRTWholeClass.solve cycleUnion 8 3 = some p) :
    8*B cycleUnion p-3*A cycleUnion p = 0 := by
  have hd : degreeBound cycleUnion ≤ 8 /. 3 := by rw [cycle_union_degree]; decide
  have hc := LRTWholeClass.solve_correct cycleUnion cycle_union_active 8 3 (by decide) hd p hp
  have hl := reflected_query_raw_nonnegative p hc.1
  have hu := hc.2 trivialPair trivial_pair_zero.1
  rw [trivial_pair_values.1,trivial_pair_values.2] at hu
  omega

theorem reflected_query_above_optimum : gamma cycleUnion < 8 /. 3 := by
  rw [cycle_union_gamma]
  decide

end Paper2Math.LRTRegression
