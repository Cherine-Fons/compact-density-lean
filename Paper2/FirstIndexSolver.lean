import Paper2.FirstIndexDegree
import Paper2.FirstEndpointMainCertificate
import Paper2.GeneralIndexCost

/-! Fractional-index facade combining first-eligible density reconstruction and
the first degree maximizer in vertex order. Fractions and witnesses are literal. -/
set_option autoImplicit false

namespace Paper2
namespace FirstIndex

def vertex {n : Nat} (G : CompactInstance n) : Fin n :=
  degreeWinnerFrom G (degreeRead (degreeVector G)) (degree_vector_correct G)

theorem vertex_first {n : Nat} (G : CompactInstance n) :
    FirstIndexDegree.FirstMaximum (vertexDegreeRatio G) (List.finRange n) (vertex G) :=
  FirstIndexDegree.winner_first G _ (degree_vector_correct G)

theorem vertex_ratio {n : Nat} (G : CompactInstance n) :
    vertexDegreeRatio G (vertex G) = degreeBound G :=
  degree_winner_from_value G _ (degree_vector_correct G)

def finish {n : Nat} (G : CompactInstance n) (density : DensityResult G) : IndexResult G :=
  finishIndexAtVertex G (degreeRead (degreeVector G)) (degree_vector_correct G) (vertex G) density

def solve {n : Nat} (G : CompactInstance n) (ha : Active G) : IndexResult G :=
  finish G (FirstEndpointGlobal.executableDensitySolver G ha)

theorem solve_formula {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (solve G ha).value = max (degreeBound G) (globalDensity G) := by
  unfold solve finish
  rw [finish_index_at_vertex_value,vertex_ratio,FirstEndpointGlobal.executable_density_solver_value]

theorem solve_preserves_value {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (solve G ha).value = densityFractionValue (executableIndexSolver G ha).value :=
  (solve_formula G ha).trans (executable_index_solver_formula G ha).symm

theorem solve_literal {n : Nat} (G : CompactInstance n) (ha : Active G) :
    LiteralIndexResult (solve G ha) :=
  finish_index_at_vertex_literal G _ (degree_vector_correct G) _ _
    (FirstEndpointGlobal.executable_density_solver_literal G ha)

/-- Both vertices and their stored unreduced fractions are fixed on the vertex branch. -/
theorem solve_vertex {n : Nat} (G : CompactInstance n) (ha : Active G)
    (h : globalDensity G ≤ degreeBound G) :
    (solve G ha).witness = .vertex (vertex G) ∧
    (solve G ha).value = degreeFractionFrom G (vertexDegree G.support) (vertex G) := by
  have hv : (solve G ha).witness = .vertex (vertex G) := by
    apply finish_index_at_vertex_on_tie
    rw [FirstEndpointGlobal.executable_density_solver_value,vertex_ratio]
    exact h
  have hl := solve_literal G ha
  simp only [LiteralIndexResult,hv] at hl
  exact ⟨hv,hl⟩

/-- On a strict density win the facade copies the entire selected density record,
including its exact shore, aligned counts and stored integer pair. -/
theorem solve_pair {n : Nat} (G : CompactInstance n) (ha : Active G)
    (h : degreeBound G < globalDensity G) :
    ∃ value U ys hy hv, FirstEndpointGlobal.executableDensitySolver G ha = .attained value U ys hy hv ∧
      (solve G ha).value = value ∧ (solve G ha).witness = .pair U ys hy := by
  have hr := FirstEndpointGlobal.executable_density_solver_value G ha
  cases he : FirstEndpointGlobal.executableDensitySolver G ha with
  | empty =>
    rw [he] at hr
    change densityFractionValue zeroDensityFraction = globalDensity G at hr
    rw [zero_density_fraction_value] at hr
    have hn := degree_bound_nonnegative G
    grind
  | attained value U ys hy hv =>
    rw [he] at hr
    change densityFractionValue value = globalDensity G at hr
    have hc : ¬integerFractionLE value (degreeFractionFrom G (degreeRead (degreeVector G)) (vertex G)) := by
      rw [integer_fraction_le_iff,degree_fraction_from_value G _ (degree_vector_correct G),vertex_ratio,hr]
      grind
    refine ⟨value,U,ys,hy,hv,rfl,?_⟩
    simp only [solve,finish,he,finishIndexAtVertex,indexVertexResult,hc,ite_false,true_and]

def executableIndexExtraProducts {n : Nat} (G : CompactInstance n) (ha : Active G) : List Int :=
  let degrees := degreeRead (degreeVector G)
  degreeScanProducts G degrees (List.finRange n) ++
    finishIndexComparisonProducts G degrees
      (vertex G) (FirstEndpointGlobal.executableDensitySolver G ha)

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
      (degree_vector_correct G) _ (FirstEndpointGlobal.executableDensitySolver G ha)
      (FirstEndpointGlobal.executable_density_solver_literal G ha) z hf

end FirstIndex

namespace FirstIndexRAM
open UnitCost

/-- Use the same counted degree array, first-maximum scan and final comparison
as the primary facade, with the first-eligible density result as input. -/
abbrev finish {n : Nat} (G : CompactInstance n) (density : DensityResult G) :=
  IndexRAM.finish G density

theorem finish_refines {n : Nat} (G : CompactInstance n) (density : DensityResult G) :
    (finish G density).value = FirstIndex.finish G density := IndexRAM.finish_refines G density

def solve {n : Nat} (G : CompactInstance n) (ha : Active G) : Counted (IndexResult G) :=
  let density := FirstEndpointRAM.countedDensitySolver G ha
  let answer := finish G density.value
  ⟨answer.value,density.operations+answer.operations⟩

theorem solve_refines {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (solve G ha).value = FirstIndex.solve G ha := by
  simp only [solve,finish_refines,FirstEndpointRAM.counted_density_solver_refines,FirstIndex.solve]

theorem solve_extra_operations {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (solve G ha).operations ≤ (FirstEndpointRAM.countedDensitySolver G ha).operations +
      24*(n+G.support.length+1) := by
  have h := IndexRAM.finish_operations_linear G (FirstEndpointRAM.countedDensitySolver G ha).value
  unfold solve finish
  dsimp only
  omega

theorem solve_polynomial_operations {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (solve G ha).operations ≤ DensityRAM.densityOperationBudget n G.support.length +
      24*(n+G.support.length+1) := by
  have h := solve_extra_operations G ha
  have hd := FirstEndpointRAM.counted_density_solver_polynomial_operations G ha
  omega

theorem solve_manuscript_rate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (solve G ha).operations ≤ indexArithmeticEnvelope n G.support.length := by
  have hi := solve_extra_operations G ha
  have hd := FirstEndpointRAM.counted_density_solver_manuscript_rate G ha
  unfold indexArithmeticEnvelope
  unfold incidenceDimension at hd
  omega

theorem solve_preserves_value {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (solve G ha).value.value =
      densityFractionValue (IndexRAM.solve G ha).value.value := by
  rw [solve_refines,IndexRAM.solve_refines,FirstIndex.solve_preserves_value]

theorem solve_vertex {n : Nat} (G : CompactInstance n) (ha : Active G)
    (h : globalDensity G ≤ degreeBound G) :
    ∃ v, FirstIndexDegree.FirstMaximum (vertexDegreeRatio G) (List.finRange n) v ∧
      (solve G ha).value.witness = .vertex v ∧
      (solve G ha).value.value = degreeFractionFrom G (vertexDegree G.support) v := by
  rw [solve_refines]
  exact ⟨FirstIndex.vertex G,FirstIndex.vertex_first G,FirstIndex.solve_vertex G ha h⟩

theorem solve_pair {n : Nat} (G : CompactInstance n) (ha : Active G)
    (h : degreeBound G < globalDensity G) :
    ∃ value U ys hy hv, (FirstEndpointRAM.countedDensitySolver G ha).value = .attained value U ys hy hv ∧
      (solve G ha).value.value = value ∧ (solve G ha).value.witness = .pair U ys hy := by
  rw [solve_refines,FirstEndpointRAM.counted_density_solver_refines]
  exact FirstIndex.solve_pair G ha h

theorem solve_output_bits {n : Nat} (G : CompactInstance n) (ha : Active G) :
    magnitudeBitLength (solve G ha).value.value.numerator ≤ multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (solve G ha).value.value.denominator ≤ multiplicityInputBits G.support+2 ∧
    indexResultPayloadBits (solve G ha).value ≤ n+3*multiplicityInputBits G.support+5 := by
  rw [solve_refines]
  have hl := FirstIndex.solve_literal G ha
  have hb := literal_index_result_bit_bounds G ha _ hl
  exact ⟨hb.1,hb.2,literal_index_result_payload_bits G ha _ hl⟩

/-- Numerical equality to the frozen suffix-priority formula even when the
earlier facade's selected vertex and physical numerator/denominator differ. -/
theorem solve_suffix_formula {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (solve G ha).value.value =
      max (FirstIndexDegree.suffixDegreeBound G) (globalDensity G) := by
  rw [solve_refines,FirstIndex.solve_formula,FirstIndexDegree.suffix_degree_bound_eq]

theorem solve_witness_attains {n : Nat} (G : CompactInstance n) (ha : Active G) :
    indexWitnessValue (solve G ha).value.witness = max (degreeBound G) (globalDensity G) := by
  rw [← (solve G ha).value.represents,solve_refines,FirstIndex.solve_formula]

theorem solve_index_of_matching_polytope {n : Nat} (G : CompactInstance n)
    (ha : Active G) (hpoly : MatchingPolytopeSufficiency G) :
    IsFractionalIndex G.support G.capacity (densityFractionValue (solve G ha).value.value) := by
  rw [solve_refines,FirstIndex.solve_preserves_value]
  exact executable_index_solver_of_matching_polytope G ha hpoly

end FirstIndexRAM
end Paper2
