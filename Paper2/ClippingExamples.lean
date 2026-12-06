import Paper2.ClippedIndexEquivalence
import Paper2.FractionalWitnesses
import Paper2.InitialUnitWitness

/-!
Kernel-checked counterexamples to preservation of the standalone modified
set-pair density and of a clipped maximizing pair's original admissibility.
The index values below follow from explicit fractional colorings and the
covering lower bound, without a matching-polytope characterization.
-/

namespace Paper2

def allCopiesOneColor {n : Nat} (es : List (SupportEdge n)) :
    FractionalColoringWeights es := [(fun _ => true,1)]

theorem all_copies_one_color_total {n : Nat} (es : List (SupportEdge n)) :
    coloringTotal (allCopiesOneColor es)=1 := by
  change (1 : Rat)+0=1
  exact Rat.add_zero _

theorem all_copies_one_color_valid {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (h : ∀ v, vertexDegree es v ≤ f v) :
    IsFractionalColoring es f (allCopiesOneColor es) := by
  constructor
  · intro p hp
    have he : p=(fun _ => true,1) := by simpa [allCopiesOneColor] using hp
    cases he
    exact ⟨by change (0 : Rat) ≤ 1; decide,
      fun v => Nat.le_trans (selected_copy_degree_le es _ v) (h v)⟩
  · intro c
    change (1 : Rat) ≤ 1+0
    rw [Rat.add_zero]
    exact Rat.le_refl

theorem fractional_index_one_of_degree_le {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (h : ∀ v, vertexDegree es v ≤ f v) (c : GraphCopy es) :
    IsFractionalIndex es f 1 :=
  ⟨allCopiesOneColor es,all_copies_one_color_valid es f h,
    all_copies_one_color_total es,
    fun w hw => fractional_coloring_total_ge_one es f w hw c⟩

def clippingExampleEdge (q : Nat) (hq : 0 < q) : SupportEdge 2 :=
  ⟨0,1,by decide,q,hq⟩

def clippingExample (q f : Nat) (hq : 0 < q) (hf : 0 < f) : CompactInstance 2 where
  support := [clippingExampleEdge q hq]
  support_nonempty := by simp
  support_simple := by simp
  capacity := fun _ => f
  capacity_pos := fun _ => hf

theorem clipping_example_degree (q f : Nat) (hq : 0 < q) (hf : 0 < f) (v : Fin 2) :
    vertexDegree (clippingExample q f hq hf).support v=q := by
  have hv : v=0 ∨ v=1 := by
    have := v.isLt
    rcases (show v.val=0 ∨ v.val=1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hv with rfl | rfl <;> simp [vertexDegree,clippingExample,clippingExampleEdge]

theorem clipping_example_clipped (q f : Nat) (hq : 0 < q) (hf : 0 < f) :
    clipCapacity (clippingExample q f hq hf).support (clippingExample q f hq hf).capacity =
      fun _ => min f q := by
  funext v
  unfold clipCapacity
  rw [clipping_example_degree]
  rfl

def unitEdgeCapacityTwo : CompactInstance 2 := clippingExample 1 2 (by decide) (by decide)
def unitEdgeCapacityOne : CompactInstance 2 := clippingExample 1 1 (by decide) (by decide)

theorem unit_edge_clipping_capacity :
    clipCapacity unitEdgeCapacityTwo.support unitEdgeCapacityTwo.capacity =
      unitEdgeCapacityOne.capacity := by
  exact clipping_example_clipped 1 2 (by decide) (by decide)

theorem unit_edge_capacity_two_admissible :
    CompactAdmissible unitEdgeCapacityTwo (singletonShore (0 : Fin 2)) [1] := by
  refine ⟨singleton_shore_nonempty _,?_,?_,?_⟩
  · exact .cons (by decide) (by decide) .nil
  · simp [singleton_shore_capacity,unitEdgeCapacityTwo,clippingExample]
  · simp [singleton_shore_capacity,unitEdgeCapacityTwo,clippingExample]

theorem unit_edge_capacity_two_pair_value :
    compactPairDensity unitEdgeCapacityTwo (singletonShore (0 : Fin 2)) [1]=1 := by
  simp [compactPairDensity,boundaryVectorDensity,scalarDensity,singleton_shore_capacity,
    singleton_internal_multiplicity,unitEdgeCapacityTwo,clippingExample]
  decide

theorem unit_edge_capacity_two_index :
    IsFractionalIndex unitEdgeCapacityTwo.support unitEdgeCapacityTwo.capacity 1 := by
  apply fractional_index_one_of_degree_le
  · intro v
    have h := clipping_example_degree 1 2 (by decide) (by decide) v
    change vertexDegree (clippingExample 1 2 (by decide) (by decide)).support v ≤ 2
    omega
  · exact UnitCopy.here ⟨0,by decide⟩

theorem unit_edge_capacity_one_index :
    IsFractionalIndex unitEdgeCapacityOne.support unitEdgeCapacityOne.capacity 1 := by
  have h := (fractional_index_clip_iff unitEdgeCapacityTwo.support
    unitEdgeCapacityTwo.capacity 1).mp unit_edge_capacity_two_index
  rw [unit_edge_clipping_capacity] at h
  exact h

theorem unit_edge_capacity_two_density : globalDensity unitEdgeCapacityTwo=1 := by
  apply Rat.le_antisymm
  · obtain ⟨w,hw,ht,_⟩ := unit_edge_capacity_two_index
    have h := fractional_coloring_density_bound unitEdgeCapacityTwo w hw
    rwa [ht] at h
  · have h := globalDensity_dominates unitEdgeCapacityTwo _ _ unit_edge_capacity_two_admissible
    rwa [unit_edge_capacity_two_pair_value] at h

theorem unit_edge_capacity_one_active : Active unitEdgeCapacityOne := by
  intro v
  change 1 ≤ vertexDegree (clippingExample 1 1 (by decide) (by decide)).support v
  rw [clipping_example_degree]
  exact Nat.le_refl _

theorem unit_edge_capacity_one_density : globalDensity unitEdgeCapacityOne=0 := by
  apply (active_density_zero_iff_total_one unitEdgeCapacityOne unit_edge_capacity_one_active).mpr
  rfl

/-- The manuscript's single-unit-edge example: density changes from 1 to 0,
while both actual covering-program optima equal 1. -/
theorem clipping_changes_density_preserves_index :
    globalDensity unitEdgeCapacityTwo=1 ∧ globalDensity unitEdgeCapacityOne=0 ∧
      IsFractionalIndex unitEdgeCapacityTwo.support unitEdgeCapacityTwo.capacity 1 ∧
      IsFractionalIndex unitEdgeCapacityOne.support unitEdgeCapacityOne.capacity 1 :=
  ⟨unit_edge_capacity_two_density,unit_edge_capacity_one_density,
    unit_edge_capacity_two_index,unit_edge_capacity_one_index⟩

def doubleEdgeCapacityThree : CompactInstance 2 := clippingExample 2 3 (by decide) (by decide)
def doubleEdgeCapacityTwo : CompactInstance 2 := clippingExample 2 2 (by decide) (by decide)

theorem double_edge_clipping_capacity :
    clipCapacity doubleEdgeCapacityThree.support doubleEdgeCapacityThree.capacity =
      doubleEdgeCapacityTwo.capacity := by
  exact clipping_example_clipped 2 3 (by decide) (by decide)

theorem clipped_pair_admissible :
    CompactAdmissible doubleEdgeCapacityTwo (singletonShore (0 : Fin 2)) [1] := by
  refine ⟨singleton_shore_nonempty _,?_,?_,?_⟩
  · exact .cons (by decide) (by decide) .nil
  · simp [singleton_shore_capacity,doubleEdgeCapacityTwo,clippingExample]
  · simp [singleton_shore_capacity,doubleEdgeCapacityTwo,clippingExample]

theorem clipped_pair_value :
    compactPairDensity doubleEdgeCapacityTwo (singletonShore (0 : Fin 2)) [1]=1 := by
  simp [compactPairDensity,boundaryVectorDensity,scalarDensity,singleton_shore_capacity,
    singleton_internal_multiplicity,doubleEdgeCapacityTwo,clippingExample]
  decide

theorem clipped_pair_maximizes :
    compactPairDensity doubleEdgeCapacityTwo (singletonShore (0 : Fin 2)) [1] =
      globalDensity doubleEdgeCapacityTwo := by
  apply Rat.le_antisymm
  · exact globalDensity_dominates doubleEdgeCapacityTwo _ _ clipped_pair_admissible
  · rw [clipped_pair_value]
    have hw := all_copies_one_color_valid doubleEdgeCapacityTwo.support
      doubleEdgeCapacityTwo.capacity (fun v => by
        change vertexDegree (clippingExample 2 2 (by decide) (by decide)).support v ≤ 2
        rw [clipping_example_degree]
        exact Nat.le_refl _)
    have h := fractional_coloring_density_bound doubleEdgeCapacityTwo _ hw
    rwa [all_copies_one_color_total] at h

/-- The oddness condition of this actual maximizing clipped pair is even under
the original positive capacities, so lifting it unchanged is invalid. -/
theorem clipped_maximizing_pair_not_original_admissible :
    ¬ CompactAdmissible doubleEdgeCapacityThree (singletonShore (0 : Fin 2)) [1] := by
  intro h
  have ho := h.2.2.1
  simp [singleton_shore_capacity,doubleEdgeCapacityThree,clippingExample] at ho

end Paper2
