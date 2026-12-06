import Paper2.AcceleratedReplaySolver
import Paper2.EmptyDescriptorCharge

/-! Execution checks on the final stored pair, deterministic shore, initial
empty report and exact per-branch charge. -/
namespace Paper2.AcceleratedOutputChecks

private def summary {n : Nat} (G : CompactInstance n) (ha : Active G) (j : DensityBranch) :
    Option (Int × Nat × List Bool) × Bool :=
  let model := DensityRAM.concreteResidualModel G j
  let answer := BranchRAM.solveWithOutput G ha j model
  let earlier := BranchRAM.solve G ha j model
  let fullGuard := AtomicReplay.acceleratedSolve G ha j
  let bits (U : OracleRAM.CountedShore n) := (List.finRange n).map (OracleRAM.shoreValue U)
  (answer.1.map (fun (q,U) => (q.numerator,q.denominator,bits U)),
   (answer.1.map (fun (p,U) => (p.numerator,p.denominator,bits U))) ==
      (fullGuard.1.map (fun (p,U) => (p.numerator,p.denominator,bits U))) &&
   answer.2 == earlier.2 && (answer.1.map (fun t => bits t.2)) == (earlier.1.map bits))

private def branches : List DensityBranch := [.low0,.low1,.high0,.high1]

private def unit := unitEdgeCapacityOne
private theorem unitActive : Active unit := OracleRAM.unit_edge_descriptor_counts.1

private def triple := clippingExample 3 1 (by decide) (by decide)
private theorem tripleActive : Active triple := by unfold Active; decide

private def triangle : CompactInstance 3 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨0,2,by decide,1,by decide⟩,
    ⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := fun _ => by decide

private theorem triangleActive : Active triangle := by unfold Active; decide

private def check : IO Unit := do
  let emptyResult : Option (Int × Nat × List Bool) × Bool := (none,true)
  let allThree := [true,true,true]
  let firstAndLast := [true,false,true]
  let expectedTriangle := [(some (2,4,allThree),true),(some (2,2,firstAndLast),true),
    (some (-6,2,allThree),true),(some (-4,2,firstAndLast),true)]
  unless branches.map (summary triangle triangleActive) == expectedTriangle do
    throw (IO.userError "Triangle stored pair, shore, or charge differs")
  unless branches.map (summary unit unitActive) == List.replicate 4 emptyResult do
    throw (IO.userError "Unit-edge empty return or charge differs")
  unless branches.map (summary triple tripleActive) ==
      [emptyResult,(some (2,2,[true,false]),true),emptyResult,emptyResult] do
    throw (IO.userError "Triple-edge stored pair, shore, or charge differs")
  unless ([DensityBranch.low1,.high0].map fun j =>
      (OracleRAM.branchResidualCounted unit j 0 1).2) == [53,80] do
    throw (IO.userError "Unit-edge zero-descriptor residual charges differ")
  IO.println "12 accelerated branch comparisons passed (5 stored pairs, 7 empty returns); both empty-family charges passed."

#eval check

end Paper2.AcceleratedOutputChecks
