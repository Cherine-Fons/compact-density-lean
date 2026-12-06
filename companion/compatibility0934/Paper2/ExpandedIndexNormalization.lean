import Paper2.IndexNormalization
import Paper2.ExpandedDensity

/-!
The floor-normalized parameter defined directly on subsets of the expanded
graph's crossing copies. Its numerator counts every internal copy, and its
denominator is the floor of half the capacity plus the selected boundary
cardinality. The maximum is independently enumerated, and then identified
with the compact-count specification. Neither enumeration is an algorithmic
implementation or part of the strongly polynomial operation count.
-/

namespace Paper2

def ExpandedFloorAdmissible {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U) : Prop :=
  shoreNonempty U ∧
    2 ≤ (shoreCapacity G U : Int)+(expandedBoundaryCount G.support U F : Int)

def expandedFloorPairDensity {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U) : Rat :=
  floorScalarDensity (shoreCapacity G U : Int)
    ((expandedInternalCopies G.support U).length : Int)
    (expandedBoundaryCount G.support U F : Int)

theorem expanded_floor_admissible_iff_compact {n : Nat} (G : CompactInstance n)
    (U : Shore n) (F : ExpandedBoundarySelection G.support U) :
    ExpandedFloorAdmissible G U F ↔
      FloorAdmissible G U (expandedCompactCounts G.support U F) := by
  have hb := expanded_compact_counts_bounded G.support U F
  simp only [ExpandedFloorAdmissible,FloorAdmissible,expanded_compact_counts_sum]
  exact ⟨fun h => ⟨h.1,hb,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem expanded_floor_pair_density_eq {n : Nat} (G : CompactInstance n)
    (U : Shore n) (F : ExpandedBoundarySelection G.support U) :
    expandedFloorPairDensity G U F =
      floorPairDensity G U (expandedCompactCounts G.support U F) := by
  simp only [expandedFloorPairDensity,floorPairDensity,
    expanded_internal_count_eq,expanded_compact_counts_sum]

theorem compact_floor_admissible_has_expanded {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : FloorAdmissible G U ys) :
    ∃ F : ExpandedBoundarySelection G.support U,
      ExpandedFloorAdmissible G U F ∧
      expandedCompactCounts G.support U F=ys ∧
      expandedFloorPairDensity G U F=floorPairDensity G U ys := by
  obtain ⟨F,hF⟩ := compact_counts_have_explicit_selection G.support U ys hy.2.1
  refine ⟨F,?_,hF,?_⟩
  · apply (expanded_floor_admissible_iff_compact G U F).mpr
    simpa only [hF] using hy
  · rw [expanded_floor_pair_density_eq,hF]

theorem expanded_floor_family_nonempty {n : Nat} (G : CompactInstance n) :
    ∃ U, ∃ F : ExpandedBoundarySelection G.support U, ExpandedFloorAdmissible G U F := by
  obtain ⟨U,x,hx⟩ := floor_family_nonempty G
  obtain ⟨ys,hy,_⟩ := floor_scalar_has_counts G U x hx
  obtain ⟨F,hF,_,_⟩ := compact_floor_admissible_has_expanded G U ys hy
  exact ⟨U,F,hF⟩

def expandedFloorPairScore {n : Nat} (G : CompactInstance n) (p : ExpandedPair G) : Rat :=
  expandedFloorPairDensity G p.1 p.2

noncomputable def expandedFloorCandidates {n : Nat} (G : CompactInstance n) :
    List (ExpandedPair G) := by
  classical
  exact (allExpandedPairs G).filter fun p => decide (ExpandedFloorAdmissible G p.1 p.2)

theorem mem_expanded_floor_candidates_iff {n : Nat} (G : CompactInstance n)
    (p : ExpandedPair G) :
    p ∈ expandedFloorCandidates G ↔ ExpandedFloorAdmissible G p.1 p.2 := by
  classical
  simp [expandedFloorCandidates,mem_all_expanded_pairs]

noncomputable def expandedFloorBestPair {n : Nat} (G : CompactInstance n) :
    Option (ExpandedPair G) :=
  finiteArgmax (expandedFloorPairScore G) (expandedFloorCandidates G)

noncomputable def expandedFloorGamma {n : Nat} (G : CompactInstance n) : Rat :=
  match expandedFloorBestPair G with
  | none => 0
  | some p => expandedFloorPairScore G p

theorem expanded_floor_best_pair_exists {n : Nat} (G : CompactInstance n) :
    ∃ p, expandedFloorBestPair G=some p := by
  cases h : expandedFloorBestPair G with
  | some p => exact ⟨p,rfl⟩
  | none =>
    have hn := (finiteArgmax_none_iff (expandedFloorPairScore G)
      (expandedFloorCandidates G)).mp h
    obtain ⟨U,F,hF⟩ := expanded_floor_family_nonempty G
    have hm := (mem_expanded_floor_candidates_iff G ⟨U,F⟩).mpr hF
    simp [hn] at hm

theorem expanded_floor_best_pair_admissible {n : Nat} (G : CompactInstance n)
    (p : ExpandedPair G) (hp : expandedFloorBestPair G=some p) :
    ExpandedFloorAdmissible G p.1 p.2 :=
  (mem_expanded_floor_candidates_iff G p).mp
    (finiteArgmax_mem (expandedFloorPairScore G) (expandedFloorCandidates G) p hp)

theorem expanded_floor_gamma_dominates {n : Nat} (G : CompactInstance n)
    (U : Shore n) (F : ExpandedBoundarySelection G.support U)
    (hF : ExpandedFloorAdmissible G U F) :
    expandedFloorPairDensity G U F ≤ expandedFloorGamma G := by
  obtain ⟨p,hp⟩ := expanded_floor_best_pair_exists G
  have hm := finiteArgmax_dominates (expandedFloorPairScore G) (expandedFloorCandidates G)
    p hp ⟨U,F⟩ ((mem_expanded_floor_candidates_iff G ⟨U,F⟩).mpr hF)
  simpa only [expandedFloorGamma,hp,expandedFloorPairScore] using hm

theorem expanded_floor_gamma_attained {n : Nat} (G : CompactInstance n) :
    ∃ U, ∃ F : ExpandedBoundarySelection G.support U,
      ExpandedFloorAdmissible G U F ∧
      expandedFloorPairDensity G U F=expandedFloorGamma G := by
  obtain ⟨p,hp⟩ := expanded_floor_best_pair_exists G
  refine ⟨p.1,p.2,expanded_floor_best_pair_admissible G p hp,?_⟩
  simp only [expandedFloorGamma,hp,expandedFloorPairScore]

/-- The compact-count maximum and the independently enumerated expanded-copy
maximum agree. The active-capacity restriction is unnecessary here. -/
theorem compact_expanded_floor_gamma_equivalence {n : Nat} (G : CompactInstance n) :
    floorGamma G=expandedFloorGamma G := by
  apply Rat.le_antisymm
  · obtain ⟨U,ys,hy,he⟩ := floor_gamma_attained G
    obtain ⟨F,hF,_,hval⟩ := compact_floor_admissible_has_expanded G U ys hy
    rw [← he,← hval]
    exact expanded_floor_gamma_dominates G U F hF
  · obtain ⟨U,F,hF,he⟩ := expanded_floor_gamma_attained G
    rw [← he,expanded_floor_pair_density_eq]
    exact floor_gamma_dominates G U (expandedCompactCounts G.support U F)
      ((expanded_floor_admissible_iff_compact G U F).mp hF)

/-- The source's normalization, with its floor parameter explicitly interpreted
on crossing subsets of the expanded graph. This is not a coloring-optimum
characterization. -/
theorem active_expanded_floor_normalization {n : Nat} (G : CompactInstance n)
    (ha : Active G) :
    max (degreeBound G) (expandedFloorGamma G)=
      max (degreeBound G) (globalDensity G) := by
  rw [← compact_expanded_floor_gamma_equivalence]
  exact active_floor_normalization G ha

end Paper2
