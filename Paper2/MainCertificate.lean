import Paper2.MainOperationBound
import Paper2.ExecutableOutputBits
import Paper2.ManuscriptBitMeasure
import Paper2.ConstructionArithmeticBounds
import Paper2.FlowStateBitBounds

/-!
Public certificate for the actual compact-density implementation.

The fields below combine exact correctness, the concrete RAM operation rate,
literal output storage, and the polynomial carrier for branch arithmetic.
Coverage of individual intermediate computations is supplied by the imported
construction, execution-trace, and flow-state theorems; the last field alone
is not a theorem about every integer in an arbitrary machine state.

The theorem has only the compact input and its active-capacity hypothesis as
arguments. No flow engine, residual oracle, iteration theorem, or cost bound
is assumed by this final interface. Index/clipping consequences and the
alternative algorithms in the manuscript's appendices are separate targets.
-/

namespace Paper2

structure MainDensityCertificate {n : Nat} (G : CompactInstance n) (ha : Active G) : Prop where
  result_refinement :
    (DensityRAM.countedDensitySolver G ha).value = executableDensitySolver G ha
  correct : DensityResultCorrect (DensityRAM.countedDensitySolver G ha).value
  exact_value :
    densityFractionValue (densityResultFraction (DensityRAM.countedDensitySolver G ha).value) =
      globalDensity G
  exact_empty_flag :
    densityResultReportsEmpty (DensityRAM.countedDensitySolver G ha).value = true ↔
      ¬ ∃ U ys, CompactAdmissible G U ys
  operations :
    (DensityRAM.countedDensitySolver G ha).operations ≤
      864000000000*incidenceDimension G*(incidenceDimension G).log2*
        OracleRAM.exactAtomicFamilyCarrier n G.support.length*
        (n+3)^3*(G.support.length+n)^2
  literal_output_bits :
    magnitudeBitLength (densityResultFraction (DensityRAM.countedDensitySolver G ha).value).numerator ≤
      multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (densityResultFraction (DensityRAM.countedDensitySolver G ha).value).denominator ≤
      multiplicityInputBits G.support+2 ∧
    densityResultPayloadBits (DensityRAM.countedDensitySolver G ha).value ≤
      n+3*multiplicityInputBits G.support+4
  branch_integer_carrier :
    strongBranchIntegerBits G ≤ 864*(roundedGraphDataSize G+2)^3

/-- Concrete end-to-end certificate for the main standalone-density algorithm.
All oracle and complexity interfaces in the implementation have been instantiated. -/
theorem main_density_certificate {n : Nat} (G : CompactInstance n) (ha : Active G) :
    MainDensityCertificate G ha := by
  refine ⟨DensityRAM.counted_density_solver_refines G ha,
    DensityRAM.counted_density_solver_correct G ha,
    DensityRAM.counted_density_solver_value G ha,
    DensityRAM.counted_density_solver_empty_iff G ha,
    DensityRAM.counted_density_solver_manuscript_rate G ha, ?_,
    strong_branch_graph_data_bit_bound G⟩
  rw [DensityRAM.counted_density_solver_refines]
  exact executable_density_solver_output_bit_bounds G ha

end Paper2
