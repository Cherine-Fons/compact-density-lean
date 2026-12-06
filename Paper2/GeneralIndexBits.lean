import Paper2.GeneralIndexSolver
import Paper2.IndexOutputBits

/-!
Literal output bit bounds after capacity clipping and actual isolate deletion.
The input budget I is the sum of the original support multiplicities' binary
lengths. Relabeling retains every multiplicity, so it retains I exactly.
The final bound concerns the numerator and denominator actually stored by the
general-capacity solver, including its explicit zero-over-one empty result.
-/
namespace Paper2

/-- Deleting isolates and relabeling vertices leaves the ordered list of edge
multiplicities intact, hence preserves its exact encoded-length budget. -/
theorem trim_support_multiplicity_input_bits {n : Nat} (es : List (SupportEdge n)) :
    multiplicityInputBits (trimSupport es)=multiplicityInputBits es := by
  have h := congrArg (fun qs : List Nat => (qs.map (fun q => q.log2+1)).sum)
    (trim_support_multiplicities es)
  simpa only [multiplicityInputBits,List.map_map,Function.comp_def] using h

theorem trim_support_total_multiplicity {n : Nat} (es : List (SupportEdge n)) :
    totalMultiplicity (trimSupport es)=totalMultiplicity es := by
  exact congrArg List.sum (trim_support_multiplicities es)

theorem clipped_trimmed_multiplicity_input_bits {n : Nat} (G : CompactInstance n) :
    multiplicityInputBits (clippedTrimmedInstance G).support=multiplicityInputBits G.support :=
  trim_support_multiplicity_input_bits G.support

theorem clipped_trimmed_total_multiplicity {n : Nat} (G : CompactInstance n) :
    totalMultiplicity (clippedTrimmedInstance G).support=totalMultiplicity G.support :=
  trim_support_total_multiplicity G.support

/-- The actual prepared graph, selected by the wrapper's option result,
retains exactly the original multiplicity input budget. -/
theorem prepared_capacity_input_multiplicity_bits {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (h : prepareCapacityInput G=some P) :
    multiplicityInputBits P.graph.support=multiplicityInputBits G.support := by
  unfold prepareCapacityInput at h
  split at h
  · simp at h
  · rename_i hne
    have he := Option.some.inj h
    cases he
    exact clipped_trimmed_multiplicity_input_bits (G.toCompact hne)

theorem prepared_capacity_input_total_multiplicity {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (h : prepareCapacityInput G=some P) :
    totalMultiplicity P.graph.support=totalMultiplicity G.support := by
  unfold prepareCapacityInput at h
  split at h
  · simp at h
  · rename_i hne
    have he := Option.some.inj h
    cases he
    exact clipped_trimmed_total_multiplicity (G.toCompact hne)

/-- Preparation cannot increase the structural dimensions and preserves both
Q and I, regardless of the original positive vertex-capacity magnitudes. -/
theorem prepared_capacity_input_size_bounds {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (h : prepareCapacityInput G=some P) :
    P.vertexCount≤n ∧ P.graph.support.length=G.support.length ∧
    totalMultiplicity P.graph.support=totalMultiplicity G.support ∧
    multiplicityInputBits P.graph.support=multiplicityInputBits G.support := by
  have hd := prepared_capacity_input_dimensions G P h
  exact ⟨hd.1,hd.2,prepared_capacity_input_total_multiplicity G P h,
    prepared_capacity_input_multiplicity_bits G P h⟩

/-- A literal I+2 bound for both stored output integers on arbitrary-capacity
input. No matching-polytope or real-weight characterization hypothesis occurs. -/
theorem general_index_fraction_bit_bounds {n : Nat} (G : CapacityInput n) :
    magnitudeBitLength (capacityIndexFraction (generalCapacityIndexSolver G)).numerator ≤
      multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (capacityIndexFraction (generalCapacityIndexSolver G)).denominator ≤
      multiplicityInputBits G.support+2 := by
  unfold generalCapacityIndexSolver
  split
  · change magnitudeBitLength zeroDensityFraction.numerator≤_ ∧
      magnitudeBitLength zeroDensityFraction.denominator≤_
    have hz : magnitudeBitLength 0=1 := by decide
    have ho : magnitudeBitLength 1=1 := by decide
    change magnitudeBitLength 0≤_ ∧ magnitudeBitLength 1≤_
    rw [hz,ho]
    omega
  · rename_i P hp
    have hb := executable_index_solver_output_bit_bounds P.graph P.active
    have hi := prepared_capacity_input_multiplicity_bits G P hp
    change magnitudeBitLength (executableIndexSolver P.graph P.active).value.numerator≤_ ∧
      magnitudeBitLength (executableIndexSolver P.graph P.active).value.denominator≤_
    rw [hi] at hb
    exact ⟨hb.1,hb.2.1⟩

/-- The active answer's fraction-plus-witness payload remains bounded in the
original dimensions. This excludes the retained prepared-instance metadata. -/
theorem prepared_index_answer_payload_bits {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (h : prepareCapacityInput G=some P) :
    indexResultPayloadBits (executableIndexSolver P.graph P.active) ≤
      n+3*multiplicityInputBits G.support+5 := by
  have hb := (executable_index_solver_output_bit_bounds P.graph P.active).2.2
  have hd := (prepared_capacity_input_dimensions G P h).1
  rw [prepared_capacity_input_multiplicity_bits G P h] at hb
  omega

end Paper2
