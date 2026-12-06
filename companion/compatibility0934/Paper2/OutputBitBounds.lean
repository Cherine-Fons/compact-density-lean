import Paper2.OutputContract
import Paper2.OracleBitBounds

/-!
Binary bounds for actual compact input coordinates and unreduced output pairs.
The output statements concern `fractionFromAdmissible`, whose stored integers
are exactly the manuscript's displayed numerator and denominator. They do not
claim a bound on arbitrary rescalings of an equivalent rational value.
-/

namespace Paper2

/-- Every bounded count is aligned with an actual capacity entry. -/
theorem integer_boundary_coordinate_bound {ys qs : List Int}
    (h : IntegerBoundaryBounds ys qs) :
    ∀ y ∈ ys, ∃ q ∈ qs, 0 ≤ y ∧ y ≤ q := by
  induction h with
  | nil => simp
  | @cons y q ys qs hy hq htail ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨q, by simp, hy, hq⟩
    · obtain ⟨r, hr, hz0, hzr⟩ := ih z hz
      exact ⟨r, by simp [hr], hz0, hzr⟩

/-- Count encodings require no more magnitude bits than their aligned capacities. -/
theorem integer_boundary_bit_sum_le {ys qs : List Int}
    (h : IntegerBoundaryBounds ys qs) :
    (ys.map magnitudeBitLength).sum ≤ (qs.map magnitudeBitLength).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons y q ys qs hy hq htail ih =>
    have habs : y.natAbs ≤ q.natAbs := by omega
    have hlog := log2_monotone_of_le habs
    simp only [List.map_cons, List.sum_cons, magnitudeBitLength] at *
    omega

/-- Restricting the support cannot increase the multiplicity encoding budget. -/
theorem multiplicity_input_bits_filter {n : Nat} (es : List (SupportEdge n))
    (p : SupportEdge n → Bool) :
    multiplicityInputBits (es.filter p) ≤ multiplicityInputBits es := by
  induction es with
  | nil => simp [multiplicityInputBits]
  | cons e es ih =>
    cases he : p e <;> simp [multiplicityInputBits, he] at * <;> omega

theorem boundary_capacity_bit_sum {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) :
    ((graphIntegerCapacities es U).map magnitudeBitLength).sum =
      multiplicityInputBits (boundaryEdges es U) := by
  simp [graphIntegerCapacities, boundaryCapacities, magnitudeBitLength,
    multiplicityInputBits, List.map_map, Function.comp_def]

/-- All boundary witness coordinates together fit within the input multiplicity bits. -/
theorem admissible_count_bit_sum_le {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    (ys.map magnitudeBitLength).sum ≤ multiplicityInputBits G.support := by
  have h := integer_boundary_bit_sum_le hy.2.1
  rw [boundary_capacity_bit_sum] at h
  exact Nat.le_trans h (multiplicity_input_bits_filter G.support (edgeCrosses U))

theorem admissible_count_length_le {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    ys.length ≤ G.support.length := by
  rw [graph_integer_boundary_counts_length hy.2.1]
  exact List.length_filter_le _ _

/-- A count value is bounded by the multiplicity of its actual crossing record. -/
theorem admissible_coordinate_multiplicity_bound {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    ∀ y ∈ ys, ∃ e ∈ boundaryEdges G.support U,
      0 ≤ y ∧ y ≤ (e.multiplicity : Int) := by
  intro y hymem
  obtain ⟨q,hq,hy0,hyq⟩ := integer_boundary_coordinate_bound hy.2.1 y hymem
  rcases List.mem_map.mp hq with ⟨a,ha,rfl⟩
  rcases List.mem_map.mp ha with ⟨e,he,rfl⟩
  exact ⟨e,he,hy0,hyq⟩

/-- Both unscaled output sums are controlled by the actual copy counts. -/
theorem admissible_output_sum_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    0 ≤ ys.sum ∧ ys.sum ≤ (boundaryMultiplicity G.support U : Int) ∧
    (internalMultiplicity G.support U : Int) + ys.sum ≤
      (totalMultiplicity G.support : Int) ∧
    (shoreCapacity G U : Int) + ys.sum ≤ 2 * (totalMultiplicity G.support : Int) := by
  have hs := integer_bounds_sum_interval hy.2.1
  rw [sum_graph_integer_capacities] at hs
  have hc := internal_plus_boundary_le_total G.support U
  have hactive := active_shore_capacity_le_degree G ha U
  have hd := shore_degree_identity G.support U
  omega

/-- The literal stored numerator and denominator are each at most twice total multiplicity. -/
theorem admissible_output_integer_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    0 ≤ (fractionFromAdmissible G U ys hy).numerator ∧
    (fractionFromAdmissible G U ys hy).numerator.natAbs ≤ 2 * totalMultiplicity G.support ∧
    0 < (fractionFromAdmissible G U ys hy).denominator ∧
    (fractionFromAdmissible G U ys hy).denominator.natAbs ≤ 2 * totalMultiplicity G.support := by
  have hb := admissible_output_sum_bounds G ha U ys hy
  have hn := admissible_numerator_nonneg G U ys hy
  have hd := admissible_denominator_pos G U ys hy
  simp only [fractionFromAdmissible]
  omega

theorem twice_total_multiplicity_input_power {n : Nat} (es : List (SupportEdge n)) :
    2 * totalMultiplicity es ≤ 2 ^ (multiplicityInputBits es + 1) := by
  have h := Nat.mul_le_mul_left 2 (total_multiplicity_input_power es)
  rw [Nat.pow_add]
  simp only [Nat.pow_one]
  omega

theorem admissible_output_power_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    (fractionFromAdmissible G U ys hy).numerator.natAbs ≤
      2 ^ (multiplicityInputBits G.support + 1) ∧
    (fractionFromAdmissible G U ys hy).denominator.natAbs ≤
      2 ^ (multiplicityInputBits G.support + 1) := by
  have h := admissible_output_integer_bounds G ha U ys hy
  have hp := twice_total_multiplicity_input_power G.support
  exact ⟨Nat.le_trans h.2.1 hp, Nat.le_trans h.2.2.2 hp⟩

/-- Each unreduced output integer has at most input multiplicity bits plus two magnitude bits. -/
theorem admissible_output_bit_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    magnitudeBitLength (fractionFromAdmissible G U ys hy).numerator ≤
      multiplicityInputBits G.support + 2 ∧
    magnitudeBitLength (fractionFromAdmissible G U ys hy).denominator ≤
      multiplicityInputBits G.support + 2 := by
  have hp := admissible_output_power_bounds G ha U ys hy
  have hn := signed_bits_of_natAbs_power_bound _ _ hp.1
  have hd := signed_bits_of_natAbs_power_bound _ _ hp.2
  unfold signedBitLength at hn hd
  omega

/-- A shore bitmap, the complete boundary witness, and the exact output pair
have this explicit aggregate magnitude-bit budget. -/
theorem compact_output_encoding_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    n + (ys.map magnitudeBitLength).sum +
      magnitudeBitLength (fractionFromAdmissible G U ys hy).numerator +
      magnitudeBitLength (fractionFromAdmissible G U ys hy).denominator ≤
      n + 3 * multiplicityInputBits G.support + 4 := by
  have hc := admissible_count_bit_sum_le G U ys hy
  have hf := admissible_output_bit_bounds G ha U ys hy
  omega

theorem empty_output_bit_bounds :
    magnitudeBitLength zeroDensityFraction.numerator = 1 ∧
    magnitudeBitLength zeroDensityFraction.denominator = 1 := by
  decide

/-- Both cross-products used to compare actual witness fractions have linear bit length. -/
theorem admissible_fraction_comparison_product_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U V : Shore n) (ys zs : List Int)
    (hy : CompactAdmissible G U ys) (hz : CompactAdmissible G V zs) :
    signedBitLength ((fractionFromAdmissible G U ys hy).numerator *
      (fractionFromAdmissible G V zs hz).denominator) ≤
      2 * multiplicityInputBits G.support + 4 ∧
    signedBitLength ((fractionFromAdmissible G V zs hz).numerator *
      (fractionFromAdmissible G U ys hy).denominator) ≤
      2 * multiplicityInputBits G.support + 4 := by
  have hU := admissible_output_power_bounds G ha U ys hy
  have hV := admissible_output_power_bounds G ha V zs hz
  have h₁ := product_bit_bound _ _ _ _ hU.1 hV.2
  have h₂ := product_bit_bound _ _ _ _ hV.1 hU.2
  omega

/-- Subtracting those products also has a fixed linear input-bit bound. -/
theorem admissible_fraction_comparison_difference_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U V : Shore n) (ys zs : List Int)
    (hy : CompactAdmissible G U ys) (hz : CompactAdmissible G V zs) :
    signedBitLength ((fractionFromAdmissible G U ys hy).numerator *
      (fractionFromAdmissible G V zs hz).denominator -
      (fractionFromAdmissible G V zs hz).numerator *
      (fractionFromAdmissible G U ys hy).denominator) ≤
      2 * multiplicityInputBits G.support + 5 := by
  have hU := admissible_output_power_bounds G ha U ys hy
  have hV := admissible_output_power_bounds G ha V zs hz
  have h := comparison_difference_bit_bound _ _ _ _ _ hU.1 hV.2 hV.1 hU.2
  omega

end Paper2
