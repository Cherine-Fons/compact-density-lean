import Paper2.MatchingIndexSolver

/-! Transport of literal density and degree witnesses through the active and
prepared index entry points using the ordered two-edge matching seed. -/
namespace Paper2.MatchingSeed

theorem active_index_pair {n : Nat} (G : CompactInstance n) (ha : Active G)
    (h : degreeBound G < globalDensity G) :
    ∃ value U ys hy hv, (countedDensitySolver G ha).value = .attained value U ys hy hv ∧
      (activeIndex G ha).value.value = value ∧ (activeIndex G ha).value.witness = .pair U ys hy := by
  have hr := (counted_density_solver_certificate G ha).2.1
  cases he : (countedDensitySolver G ha).value with
  | empty =>
    rw [he] at hr
    change densityFractionValue zeroDensityFraction = globalDensity G at hr
    rw [zero_density_fraction_value] at hr
    have hn := degree_bound_nonnegative G
    grind
  | attained value U ys hy hv =>
    rw [he] at hr
    change densityFractionValue value = globalDensity G at hr
    have hc : ¬integerFractionLE value
        (degreeFractionFrom G (degreeRead (degreeVector G)) (FirstIndex.vertex G)) := by
      rw [integer_fraction_le_iff,degree_fraction_from_value G _ (degree_vector_correct G),
        FirstIndex.vertex_ratio,hr]
      grind
    refine ⟨value,U,ys,hy,hv,rfl,?_⟩
    simp only [active_index_refines,FirstIndex.finish,he,finishIndexAtVertex,indexVertexResult,hc,
      ite_false,true_and]

theorem general_index_prepared_payload_bits {n : Nat} (G : CapacityInput n) (P : ActiveCapacityInput)
    (hp : prepareCapacityInput G = some P) :
    indexResultPayloadBits (activeIndex P.graph P.active).value ≤ n+3*multiplicityInputBits G.support+5 := by
  have hb := (active_index_output_bits P.graph P.active).2.2
  rw [prepared_capacity_input_multiplicity_bits G P hp] at hb
  have hd := (prepared_capacity_input_dimensions G P hp).1
  omega

theorem general_index_edgeless_output {n : Nat} (G : CapacityInput n) (he : G.support = []) :
    capacityIndexFraction (generalIndex G).value = zeroDensityFraction ∧
    capacityIndexReportsEdgeless (generalIndex G).value = true := by
  rw [general_index_refines]
  have hp := (prepare_capacity_input_empty_iff G).mpr he
  unfold generalAnswer
  split
  · exact ⟨rfl,rfl⟩
  · rename_i P hh
    rw [hh] at hp
    contradiction

theorem active_index_comparison_product_bits {n : Nat} (G : CompactInstance n) (ha : Active G) :
    ∀ z ∈ degreeScanProducts G (degreeRead (degreeVector G)) (List.finRange n) ++
      finishIndexComparisonProducts G (degreeRead (degreeVector G)) (FirstIndex.vertex G)
        (countedDensitySolver G ha).value, signedBitLength z ≤ 2*multiplicityInputBits G.support+3 := by
  intro z hz
  rcases List.mem_append.mp hz with hs | hf
  · have hb := degree_scan_products_bit_bound G ha (degreeRead (degreeVector G))
      (degree_vector_correct G) (List.finRange n) z hs
    omega
  · exact finish_index_comparison_products_bit_bound G ha (degreeRead (degreeVector G))
      (degree_vector_correct G) _ _ (density_literal G ha) z hf

end Paper2.MatchingSeed
