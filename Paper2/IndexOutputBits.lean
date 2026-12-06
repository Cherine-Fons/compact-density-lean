import Paper2.IndexFormulaSolver
import Paper2.ExecutableOutputBits

/-!
Literal integer and bit bounds for the executable degree/density maximum.
The proofs concern the stored numerator and denominator selected by the
actual solver, not merely another fraction with the same rational value.
The additional cross-product scan and final comparison are traced explicitly.
-/

namespace Paper2

/-- Every numerator and denominator used in the active degree scan is at most
Q, the total multiplicity. No expanded copy list is constructed. -/
theorem degree_fraction_integer_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v=vertexDegree G.support v) (v : Fin n) :
    (degreeFractionFrom G degrees v).numerator.natAbs ≤ totalMultiplicity G.support ∧
    (degreeFractionFrom G degrees v).denominator.natAbs ≤ totalMultiplicity G.support := by
  have hv := degree_cache_vertex_degree_le_total G.support v
  have hf := ha v
  simp only [degreeFractionFrom,Int.natAbs_natCast,hd]
  omega

theorem degree_fraction_power_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v=vertexDegree G.support v) (v : Fin n) :
    (degreeFractionFrom G degrees v).numerator.natAbs ≤ 2^multiplicityInputBits G.support ∧
    (degreeFractionFrom G degrees v).denominator.natAbs ≤ 2^multiplicityInputBits G.support := by
  have hb := degree_fraction_integer_bounds G ha degrees hd v
  have hp := total_multiplicity_input_power G.support
  omega

theorem degree_fraction_bit_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v=vertexDegree G.support v) (v : Fin n) :
    magnitudeBitLength (degreeFractionFrom G degrees v).numerator ≤
      multiplicityInputBits G.support+1 ∧
    magnitudeBitLength (degreeFractionFrom G degrees v).denominator ≤
      multiplicityInputBits G.support+1 := by
  have hp := degree_fraction_power_bounds G ha degrees hd v
  have hn := signed_bits_of_natAbs_power_bound _ _ hp.1
  have hd := signed_bits_of_natAbs_power_bound _ _ hp.2
  unfold signedBitLength at hn hd
  omega

/-- Bounds both products, before their comparison, for every two vertices. -/
theorem degree_comparison_product_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v=vertexDegree G.support v) (a b : Fin n) :
    signedBitLength ((degrees a : Int)*(G.capacity b : Int)) ≤
      2*multiplicityInputBits G.support+2 ∧
    signedBitLength ((degrees b : Int)*(G.capacity a : Int)) ≤
      2*multiplicityInputBits G.support+2 := by
  have ha' := degree_fraction_power_bounds G ha degrees hd a
  have hb' := degree_fraction_power_bounds G ha degrees hd b
  have hl := product_bit_bound _ _ _ _ ha'.1 hb'.2
  have hr := product_bit_bound _ _ _ _ hb'.1 ha'.2
  change signedBitLength ((degrees a : Int)*(G.capacity b : Int)) ≤ _ at hl
  change signedBitLength ((degrees b : Int)*(G.capacity a : Int)) ≤ _ at hr
  omega

/-- Exactly the two products at each comparison in degreeScanFrom. The winning
vertex of the already scanned suffix determines the next comparison operands. -/
def degreeScanProducts {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    List (Fin n) → List Int
  | [] => []
  | a :: rest =>
    degreeScanProducts G degrees rest ++
      match degreeScanFrom G degrees rest with
      | none => []
      | some b => [(degrees a : Int)*(G.capacity b : Int),
          (degrees b : Int)*(G.capacity a : Int)]

theorem degree_scan_products_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v=vertexDegree G.support v) (vs : List (Fin n)) :
    ∀ z ∈ degreeScanProducts G degrees vs,
      signedBitLength z ≤ 2*multiplicityInputBits G.support+2 := by
  induction vs with
  | nil => simp [degreeScanProducts]
  | cons a rest ih =>
    intro z hz
    simp only [degreeScanProducts,List.mem_append] at hz
    rcases hz with hz | hz
    · exact ih z hz
    · cases hs : degreeScanFrom G degrees rest with
      | none => simp [hs] at hz
      | some b =>
        have hp := degree_comparison_product_bits G ha degrees hd a b
        simp only [hs,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl
        · exact hp.1
        · exact hp.2

/-- Literal output identity, with the relevant fraction determined by the
actual vertex-or-pair witness. Equality of rational values alone is weaker. -/
def LiteralIndexResult {n : Nat} {G : CompactInstance n} (result : IndexResult G) : Prop :=
  match result.witness with
  | .vertex v => result.value=degreeFractionFrom G (vertexDegree G.support) v
  | .pair U ys hy => result.value=fractionFromAdmissible G U ys hy

theorem index_vertex_result_literal {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v=vertexDegree G.support v) (v : Fin n) :
    LiteralIndexResult (indexVertexResult G degrees hd v) := by
  change degreeFractionFrom G degrees v=degreeFractionFrom G (vertexDegree G.support) v
  have he : degrees=vertexDegree G.support := funext hd
  rw [he]

theorem finish_index_at_vertex_literal {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v=vertexDegree G.support v)
    (v : Fin n) (density : DensityResult G) (hl : LiteralDensityResult density) :
    LiteralIndexResult (finishIndexAtVertex G degrees hd v density) := by
  cases density with
  | empty => exact index_vertex_result_literal G degrees hd v
  | attained value U ys hy hv =>
    simp only [finishIndexAtVertex]
    split
    · exact index_vertex_result_literal G degrees hd v
    · exact hl

theorem finish_index_literal {n : Nat} (G : CompactInstance n)
    (density : DensityResult G) (hl : LiteralDensityResult density) :
    LiteralIndexResult (finishIndex G density) :=
  finish_index_at_vertex_literal G (degreeRead (degreeVector G)) (degree_vector_correct G)
    _ density hl

theorem executable_index_solver_literal {n : Nat} (G : CompactInstance n) (ha : Active G) :
    LiteralIndexResult (executableIndexSolver G ha) :=
  finish_index_literal G _ (executable_density_solver_literal G ha)

theorem literal_index_result_bit_bounds {n : Nat} (G : CompactInstance n) (ha : Active G)
    (result : IndexResult G) (hl : LiteralIndexResult result) :
    magnitudeBitLength result.value.numerator ≤ multiplicityInputBits G.support+2 ∧
    magnitudeBitLength result.value.denominator ≤ multiplicityInputBits G.support+2 := by
  cases hw : result.witness with
  | vertex v =>
    simp only [LiteralIndexResult,hw] at hl
    rw [hl]
    have hb := degree_fraction_bit_bounds G ha (vertexDegree G.support) (fun _ => rfl) v
    omega
  | pair U ys hy =>
    simp only [LiteralIndexResult,hw] at hl
    rw [hl]
    exact admissible_output_bit_bounds G ha U ys hy

def indexWitnessPayloadBits {n : Nat} {G : CompactInstance n} : IndexWitness G → Nat
  | .vertex v => magnitudeBitLength (v.val : Int)
  | .pair _ ys _ => n+(ys.map magnitudeBitLength).sum

/-- A vertex uses its binary index; a pair uses the shore bitmap and aligned
bounded counts. The result payload adds two integer magnitudes and a tag bit. -/
def indexResultPayloadBits {n : Nat} {G : CompactInstance n} (result : IndexResult G) : Nat :=
  indexWitnessPayloadBits result.witness+magnitudeBitLength result.value.numerator+
    magnitudeBitLength result.value.denominator+1

theorem index_witness_payload_bits_le {n : Nat} (G : CompactInstance n)
    (witness : IndexWitness G) :
    indexWitnessPayloadBits witness ≤ n+multiplicityInputBits G.support := by
  cases witness with
  | vertex v =>
    have hlog := Nat.log2_le_self v.val
    have hv := v.isLt
    simp only [indexWitnessPayloadBits,magnitudeBitLength,Int.natAbs_natCast]
    omega
  | pair U ys hy =>
    have hc := admissible_count_bit_sum_le G U ys hy
    change n+(ys.map magnitudeBitLength).sum ≤ _
    omega

theorem literal_index_result_payload_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (result : IndexResult G) (hl : LiteralIndexResult result) :
    indexResultPayloadBits result ≤ n+3*multiplicityInputBits G.support+5 := by
  have hv := index_witness_payload_bits_le G result.witness
  have hb := literal_index_result_bit_bounds G ha result hl
  unfold indexResultPayloadBits
  omega

/-- The final stored fraction and complete tagged witness payload have bounds
at the actual executable entry point. No output rescaling assumption remains. -/
theorem executable_index_solver_output_bit_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) :
    magnitudeBitLength (executableIndexSolver G ha).value.numerator ≤
      multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (executableIndexSolver G ha).value.denominator ≤
      multiplicityInputBits G.support+2 ∧
    indexResultPayloadBits (executableIndexSolver G ha) ≤
      n+3*multiplicityInputBits G.support+5 := by
  have hl := executable_index_solver_literal G ha
  have hb := literal_index_result_bit_bounds G ha _ hl
  exact ⟨hb.1,hb.2,literal_index_result_payload_bits G ha _ hl⟩

/-- Products in the final comparison against the winning degree fraction.
There is no comparison when the density family is empty. -/
def finishIndexComparisonProducts {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (v : Fin n) : DensityResult G → List Int
  | .empty => []
  | .attained value _ _ _ _ =>
      [value.numerator*(degreeFractionFrom G degrees v).denominator,
        (degreeFractionFrom G degrees v).numerator*value.denominator]

theorem finish_index_comparison_products_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v=vertexDegree G.support v) (v : Fin n)
    (density : DensityResult G) (hl : LiteralDensityResult density) :
    ∀ z ∈ finishIndexComparisonProducts G degrees v density,
      signedBitLength z ≤ 2*multiplicityInputBits G.support+3 := by
  cases density with
  | empty => simp [finishIndexComparisonProducts]
  | attained value U ys hy hv =>
    change value=fractionFromAdmissible G U ys hy at hl
    have hD := admissible_output_power_bounds G ha U ys hy
    have hV := degree_fraction_power_bounds G ha degrees hd v
    have hleft := product_bit_bound _ _ _ _ hD.1 hV.2
    have hright := product_bit_bound _ _ _ _ hV.1 hD.2
    intro z hz
    simp only [finishIndexComparisonProducts,hl,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> omega

/-- This trace contains precisely the degree scan and final index-comparison
products beyond the already bounded density solver. -/
def executableIndexExtraProducts {n : Nat} (G : CompactInstance n) (ha : Active G) : List Int :=
  let degrees := degreeRead (degreeVector G)
  degreeScanProducts G degrees (List.finRange n) ++
    finishIndexComparisonProducts G degrees
      (degreeWinnerFrom G degrees (degree_vector_correct G)) (executableDensitySolver G ha)

theorem executable_index_extra_products_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) : ∀ z ∈ executableIndexExtraProducts G ha,
      signedBitLength z ≤ 2*multiplicityInputBits G.support+3 := by
  intro z hz
  simp only [executableIndexExtraProducts,List.mem_append] at hz
  rcases hz with hs | hf
  · have hb := degree_scan_products_bit_bound G ha (degreeRead (degreeVector G))
      (degree_vector_correct G) (List.finRange n) z hs
    omega
  · exact finish_index_comparison_products_bit_bound G ha (degreeRead (degreeVector G))
      (degree_vector_correct G) _ (executableDensitySolver G ha)
      (executable_density_solver_literal G ha) z hf

end Paper2
