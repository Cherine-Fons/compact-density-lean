import Paper2.MatchingShoreBounds

/-! Lower-bound certificates for the actual fractional covering program. -/
namespace Paper2

/-- The expanded odd-pair ratio is bounded by the total of every genuine
fractional coloring. The proof uses copy cardinalities and double counting. -/
theorem fractional_coloring_expanded_pair_bound {n : Nat} (G : CompactInstance n)
    (w : FractionalColoringWeights G.support) (hw : IsFractionalColoring G.support G.capacity w)
    (U : Shore n) (F : ExpandedBoundarySelection G.support U) (hF : ExpandedAdmissible G U F) :
    expandedPairDensity G U F ≤ coloringTotal w := by
  have hb := fractional_cover_subset_bound G.support G.capacity w hw
    (pairCopySet G.support U F)
    ((shoreCapacity G U + expandedBoundaryCount G.support U F)/2)
    (fun M hM => matching_pair_floor_bound G U F M hM)
  rw [pair_copy_set_size] at hb
  have hodd := hF.2.1
  have hlarge := hF.2.2
  have he : (shoreCapacity G U : Int) + (expandedBoundaryCount G.support U F : Int)-1 =
      2*((shoreCapacity G U + expandedBoundaryCount G.support U F)/2 : Nat) := by omega
  have hd : 0 < (shoreCapacity G U : Int) + (expandedBoundaryCount G.support U F : Int)-1 := by omega
  unfold expandedPairDensity scalarDensity
  rw [expanded_internal_count_eq,Rat.divInt_eq_div]
  apply Rat.le_of_mul_le_mul_right (c :=
    (((shoreCapacity G U : Int)+(expandedBoundaryCount G.support U F : Int)-1 : Int) : Rat))
    ?_ (Rat.intCast_pos.mpr hd)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.intCast_pos.mpr hd))]
  rw [he]
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_natCast]
  have hh := Rat.mul_le_mul_of_nonneg_left hb (show (0 : Rat)≤2 by decide)
  simp only [Rat.natCast_add] at hh
  grind

/-- A compact witness is an actual lower bound for every feasible fractional
coloring, by the already proved compact/expanded-copy equivalence. -/
theorem fractional_coloring_pair_bound {n : Nat} (G : CompactInstance n)
    (w : FractionalColoringWeights G.support) (hw : IsFractionalColoring G.support G.capacity w)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    compactPairDensity G U ys ≤ coloringTotal w := by
  obtain ⟨F,hF,_,hval⟩ := compact_admissible_has_expanded G U ys hy
  rw [← hval]
  exact fractional_coloring_expanded_pair_bound G w hw U F hF

/-- The empty admissible-family convention is compatible with genuine covers. -/
theorem fractional_coloring_density_bound {n : Nat} (G : CompactInstance n)
    (w : FractionalColoringWeights G.support) (hw : IsFractionalColoring G.support G.capacity w) :
    globalDensity G ≤ coloringTotal w := by
  classical
  by_cases h : ∃ U ys, CompactAdmissible G U ys
  · obtain ⟨U,ys,hy,hval⟩ := globalDensity_attained G h
    rw [← hval]
    exact fractional_coloring_pair_bound G w hw U ys hy
  · rw [globalDensity_of_empty G h]
    exact fractional_coloring_total_nonnegative G.support G.capacity w hw

/-- The selected maximum is always a valid lower bound. This theorem asserts
no matching-polytope sufficiency and constructs no optimal coloring. -/
theorem fractional_coloring_degree_density_bound {n : Nat} (G : CompactInstance n)
    (w : FractionalColoringWeights G.support) (hw : IsFractionalColoring G.support G.capacity w) :
    max (degreeBound G) (globalDensity G) ≤ coloringTotal w := by
  have hd := fractional_coloring_degree_bound G w hw
  have hp := fractional_coloring_density_bound G w hw
  grind

theorem fractional_index_vertex_lower_bound {n : Nat} (G : CompactInstance n) (t : Rat)
    (ht : IsFractionalIndex G.support G.capacity t) (v : Fin n) : vertexDegreeRatio G v ≤ t := by
  obtain ⟨w,hw,he,_⟩ := ht
  rw [← he]
  exact fractional_coloring_vertex_bound G w hw v

theorem fractional_index_pair_lower_bound {n : Nat} (G : CompactInstance n) (t : Rat)
    (ht : IsFractionalIndex G.support G.capacity t) (U : Shore n) (ys : List Int)
    (hy : CompactAdmissible G U ys) : compactPairDensity G U ys ≤ t := by
  obtain ⟨w,hw,he,_⟩ := ht
  rw [← he]
  exact fractional_coloring_pair_bound G w hw U ys hy

theorem fractional_index_degree_density_lower_bound {n : Nat} (G : CompactInstance n) (t : Rat)
    (ht : IsFractionalIndex G.support G.capacity t) : max (degreeBound G) (globalDensity G) ≤ t := by
  obtain ⟨w,hw,he,_⟩ := ht
  rw [← he]
  exact fractional_coloring_degree_density_bound G w hw

/-- Once an actual coloring of the computed value is supplied, the lower-bound
proofs establish exact optimality. The existence hypothesis is deliberately
visible: it is the remaining matching-polytope direction. -/
theorem fractional_index_of_attaining_cover {n : Nat} (G : CompactInstance n)
    (w : FractionalColoringWeights G.support) (hw : IsFractionalColoring G.support G.capacity w)
    (ht : coloringTotal w = max (degreeBound G) (globalDensity G)) :
    IsFractionalIndex G.support G.capacity (max (degreeBound G) (globalDensity G)) := by
  exact ⟨w,hw,ht,fun w' hw' => fractional_coloring_degree_density_bound G w' hw'⟩

end Paper2
