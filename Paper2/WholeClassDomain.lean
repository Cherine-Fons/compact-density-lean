import Paper2.BinaryIncidence
import Paper2.BranchSizeBounds
import Paper2.FractionalDegree

/-!
The actual whole-class domain of Appendix B. A pair is a vertex shore and a
Boolean selection of the compact support records. The selection must lie in
the shore boundary. WPlus and WZero are the positive and zero denominator
parts of the odd family; neither is presumed nonempty.
-/

namespace Paper2.WholeClass

open scoped Rat

abbrev Pair {n : Nat} (G : CompactInstance n) := Shore n × Shore G.support.length

def edgeAt {n : Nat} (G : CompactInstance n) (i : Fin G.support.length) : SupportEdge n := G.support[i.val]

def selectedQ {n : Nat} (G : CompactInstance n) (p : Pair G) : Nat :=
  (((List.finRange G.support.length).filter p.2).map fun i => (edgeAt G i).multiplicity).sum

def A {n : Nat} (G : CompactInstance n) (p : Pair G) : Int :=
  2 * ((internalMultiplicity G.support p.1 : Int) + (selectedQ G p : Int))

def B {n : Nat} (G : CompactInstance n) (p : Pair G) : Int :=
  (shoreCapacity G p.1 : Int) + (selectedQ G p : Int) - 1

def BoundarySelected {n : Nat} (G : CompactInstance n) (p : Pair G) : Prop :=
  ∀ i, p.2 i = true → edgeCrosses p.1 (edgeAt G i) = true

def OddPair {n : Nat} (G : CompactInstance n) (p : Pair G) : Prop :=
  shoreNonempty p.1 ∧ BoundarySelected G p ∧
    ((shoreCapacity G p.1 : Int) + (selectedQ G p : Int)) % 2 = 1

def WPlus {n : Nat} (G : CompactInstance n) (p : Pair G) : Prop :=
  OddPair G p ∧ 0 < B G p

def WZero {n : Nat} (G : CompactInstance n) (p : Pair G) : Prop :=
  OddPair G p ∧ B G p = 0

def ratio {n : Nat} (G : CompactInstance n) (p : Pair G) : Rat := A G p /. B G p

def allPairs {n : Nat} (G : CompactInstance n) : List (Pair G) :=
  (allShores n).flatMap fun U => (allShores G.support.length).map fun F => (U, F)

noncomputable def fullDomain {n : Nat} (G : CompactInstance n) : List (Pair G) := by
  classical
  exact (allPairs G).filter fun p => decide (OddPair G p)

noncomputable def positiveDomain {n : Nat} (G : CompactInstance n) : List (Pair G) :=
  (fullDomain G).filter fun p => decide (0 < B G p)

noncomputable def bestPair {n : Nat} (G : CompactInstance n) : Option (Pair G) :=
  finiteArgmax (ratio G) (positiveDomain G)

noncomputable def gamma {n : Nat} (G : CompactInstance n) : Rat :=
  match bestPair G with
  | none => 0
  | some p => ratio G p

theorem support_index_map {n : Nat} (G : CompactInstance n) :
    (List.finRange G.support.length).map (edgeAt G) = G.support := by
  simp [List.finRange, List.map_ofFn, Function.comp_def, edgeAt]

theorem boundary_index_map {n : Nat} (G : CompactInstance n) (U : Shore n) :
    (((List.finRange G.support.length).filter fun i => edgeCrosses U (edgeAt G i)).map (edgeAt G)) =
      boundaryEdges G.support U := by
  have hh := List.filter_map (f := edgeAt G) (p := edgeCrosses U)
    (l := List.finRange G.support.length)
  rw [support_index_map] at hh
  exact hh.symm

theorem selected_q_le_boundary {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : BoundarySelected G p) : selectedQ G p ≤ boundaryMultiplicity G.support p.1 := by
  have hs : ∀ is : List (Fin G.support.length),
      ((is.filter p.2).map fun i => (edgeAt G i).multiplicity).sum ≤
      ((is.filter fun i => edgeCrosses p.1 (edgeAt G i)).map fun i => (edgeAt G i).multiplicity).sum := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      cases hf : p.2 i <;> cases hc : edgeCrosses p.1 (edgeAt G i) <;>
        simp [hf, hc] <;> (try omega)
      exact False.elim (by have := hp i hf; simp [hc] at this)
  have hsum := sum_boundary_capacities G.support p.1
  unfold boundaryCapacities at hsum
  rw [← boundary_index_map] at hsum
  simp only [List.map_map, Function.comp_def] at hsum
  rw [← hsum]
  exact hs _

theorem odd_denominator_nonnegative {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : OddPair G p) : 0 ≤ B G p := by
  have hs := shore_capacity_pos G p.1 hp.1
  unfold B
  omega

theorem numerator_nonnegative {n : Nat} (G : CompactInstance n) (p : Pair G) : 0 ≤ A G p := by
  unfold A
  omega

/-- The zero-denominator part really contributes only the zero residual. -/
theorem zero_pair_numerator {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : WZero G p) : A G p = 0 ∧ selectedQ G p = 0 ∧ shoreCapacity G p.1 = 1 := by
  have hs := shore_capacity_pos G p.1 hp.1.1
  have hB := hp.2
  unfold B at hB
  have hcap : shoreCapacity G p.1 = 1 := by omega
  have hsel : selectedQ G p = 0 := by omega
  have hi := internal_multiplicity_zero_of_capacity_one G p.1 hcap
  exact ⟨by simp [A, hi, hsel], hsel, hcap⟩

theorem odd_pair_partition {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : OddPair G p) : WPlus G p ∨ WZero G p := by
  have hb := odd_denominator_nonnegative G p hp
  by_cases hz : B G p = 0
  · exact Or.inr ⟨hp, hz⟩
  · exact Or.inl ⟨hp, by omega⟩

def counts {n : Nat} (G : CompactInstance n) (p : Pair G) : List Int :=
  (((List.finRange G.support.length).filter fun i => edgeCrosses p.1 (edgeAt G i)).map
    fun i => if p.2 i then ((edgeAt G i).multiplicity : Int) else 0)

theorem whole_class_counts_bounded {n : Nat} (G : CompactInstance n) (p : Pair G) :
    GraphIntegerBoundaryCounts G.support p.1 (counts G p) := by
  unfold GraphIntegerBoundaryCounts graphIntegerCapacities boundaryCapacities
  rw [← boundary_index_map]
  simp only [List.map_map, Function.comp_def]
  have hh (is : List (Fin G.support.length)) :
      IntegerBoundaryBounds (is.map fun i => if p.2 i then ((edgeAt G i).multiplicity : Int) else 0)
        (is.map fun i => ((edgeAt G i).multiplicity : Int)) := by
    induction is with
    | nil => exact .nil
    | cons i is ih =>
      apply IntegerBoundaryBounds.cons _ _ ih <;> cases hf : p.2 i <;> simp [hf]
  exact hh _

theorem whole_class_counts_sum {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : BoundarySelected G p) : (counts G p).sum = (selectedQ G p : Int) := by
  have hh (is : List (Fin G.support.length)) :
      ((is.filter fun i => edgeCrosses p.1 (edgeAt G i)).map
        fun i => if p.2 i then ((edgeAt G i).multiplicity : Int) else 0).sum =
      (((is.filter p.2).map fun i => (edgeAt G i).multiplicity).sum : Int) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      cases hf : p.2 i <;> cases hc : edgeCrosses p.1 (edgeAt G i) <;>
        simp [hf, hc, ih, Int.natCast_add]
      exact False.elim (by have := hp i hf; simp [hc] at this)
  exact hh _

theorem positive_pair_admissible {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : WPlus G p) : CompactAdmissible G p.1 (counts G p) := by
  have hs := whole_class_counts_sum G p hp.1.2.1
  have hb := hp.2
  have ho := hp.1.2.2
  unfold B at hb
  refine ⟨hp.1.1, whole_class_counts_bounded G p, ?_, ?_⟩
  · simpa only [hs] using ho
  · omega

theorem whole_class_ratio_exact {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : BoundarySelected G p) : ratio G p = compactPairDensity G p.1 (counts G p) := by
  unfold ratio A B compactPairDensity boundaryVectorDensity scalarDensity
  rw [whole_class_counts_sum G p hp]

theorem mem_full_domain_iff {n : Nat} (G : CompactInstance n) (p : Pair G) :
    p ∈ fullDomain G ↔ OddPair G p := by
  classical
  have hm : p ∈ allPairs G := by
    exact List.mem_flatMap.mpr ⟨p.1, mem_allShores p.1,
      List.mem_map.mpr ⟨p.2, mem_allShores p.2, rfl⟩⟩
  simp [fullDomain, hm]

theorem mem_positive_domain_iff {n : Nat} (G : CompactInstance n) (p : Pair G) :
    p ∈ positiveDomain G ↔ WPlus G p := by
  simp only [positiveDomain, List.mem_filter, decide_eq_true_eq, mem_full_domain_iff, WPlus]

theorem best_pair_none_iff {n : Nat} (G : CompactInstance n) :
    bestPair G = none ↔ ¬ ∃ p, WPlus G p := by
  rw [bestPair, finiteArgmax_none_iff, List.eq_nil_iff_forall_not_mem]
  simp only [mem_positive_domain_iff, not_exists]

theorem best_pair_positive {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : bestPair G = some p) : WPlus G p := by
  exact (mem_positive_domain_iff G p).mp
    (finiteArgmax_mem (ratio G) (positiveDomain G) p hp)

theorem gamma_dominates {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : WPlus G p) : ratio G p ≤ gamma G := by
  cases hb : bestPair G with
  | none => exact False.elim ((best_pair_none_iff G).mp hb ⟨p, hp⟩)
  | some q =>
    have hm := finiteArgmax_dominates (ratio G) (positiveDomain G) q hb p
      ((mem_positive_domain_iff G p).mpr hp)
    simpa only [gamma, hb] using hm

theorem gamma_attained {n : Nat} (G : CompactInstance n) (hne : ∃ p, WPlus G p) :
    ∃ p, WPlus G p ∧ ratio G p = gamma G := by
  cases hb : bestPair G with
  | none => exact False.elim ((best_pair_none_iff G).mp hb hne)
  | some p => exact ⟨p, best_pair_positive G p hb, by simp [gamma, hb]⟩

theorem gamma_nonnegative {n : Nat} (G : CompactInstance n) : 0 ≤ gamma G := by
  cases hb : bestPair G with
  | none => simp [gamma, hb]
  | some p =>
    have hp := best_pair_positive G p hb
    simp only [gamma, hb, ratio]
    exact (Rat.divInt_nonneg_iff_of_pos_right hp.2).mpr (numerator_nonnegative G p)

theorem gamma_le_density {n : Nat} (G : CompactInstance n) : gamma G ≤ globalDensity G := by
  cases hb : bestPair G with
  | none =>
    simp only [gamma, hb]
    classical
    by_cases he : ∃ U ys, CompactAdmissible G U ys
    · obtain ⟨U, ys, hy, hr⟩ := globalDensity_attained G he
      rw [← hr]
      have hx := fixed_shore_selection_scalar_feasible hy.2
      have hx0 := hx.1
      apply (Rat.divInt_nonneg_iff_of_pos_right (scalar_denominator_pos hx.2.2.2)).mpr
      omega
    · rw [globalDensity_of_empty G he]
      exact Rat.le_refl
  | some p =>
    have hp := best_pair_positive G p hb
    simp only [gamma, hb]
    rw [whole_class_ratio_exact G p hp.1.2.1]
    exact globalDensity_dominates G p.1 (counts G p) (positive_pair_admissible G p hp)

theorem numerator_bound {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hp : BoundarySelected G p) : 0 ≤ A G p ∧ A G p ≤ 2 * (totalMultiplicity G.support : Int) := by
  have hq := selected_q_le_boundary G p hp
  have ht := internal_plus_boundary_le_total G.support p.1
  unfold A
  omega

theorem denominator_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : Pair G) (hp : WPlus G p) :
    1 ≤ B G p ∧ B G p ≤ 3 * (totalMultiplicity G.support : Int) - 1 := by
  have hq := selected_q_le_boundary G p hp.1.2.1
  have hb := boundary_multiplicity_le_total G.support p.1
  have hs := active_shore_size_bounds G ha p.1
  have hpos := hp.2
  unfold B at *
  omega

end Paper2.WholeClass
