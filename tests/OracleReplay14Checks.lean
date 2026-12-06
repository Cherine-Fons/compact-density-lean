import Paper2.ReplayBranchCost
import Paper2.EmptyDescriptorCharge

namespace Paper2.OracleReplayChecks

private def triangle : CompactInstance 3 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨0,2,by decide,1,by decide⟩,
    ⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := by decide

private def signature (result : Option (Shore 3 × Int)) : Option (List Bool × Int) :=
  result.map fun p => ((List.finRange 3).map p.1, p.2)

private def check : IO Unit := do
  let mut equalMinimaSeen := false
  let mut skipped := false
  let mut queries := 0
  for j in [DensityBranch.low0,.low1,.high0,.high1] do
    for (a,b) in [((-1 : Int),1),(0,1),(1,1),(3,2)] do
      let atoms := branchAtoms triangle j
      let pairs := atoms.filterMap (AtomicReplay.atomicResult triangle j a b)
      let literal := AtomicReplay.branchResult triangle j a b
      let actual := (OracleRAM.branchResidualCounted triangle j a b).1.map fun r =>
        (OracleRAM.shoreValue r, clearedResidual triangle j a b (OracleRAM.shoreValue r))
      let measured := AtomicReplay.branchResultCounted triangle j a b
      let recovered := measured.1.map fun p => (OracleRAM.shoreValue p.1,p.2)
      unless signature recovered == signature literal do
        throw <| IO.userError "Forward feasibility and recovered-score scan disagrees"
      unless signature literal == signature actual do
        throw <| IO.userError "Cut recovery or winner disagrees with the counted oracle"
      skipped := skipped || (atoms.any fun f => !(AtomicReplay.eligible f))
      if let some (_,v) := literal then
        let ties := pairs.filter fun p => p.2 == v
        equalMinimaSeen := equalMinimaSeen || ties.length > 1
        unless signature ties.head? == signature actual do
          throw <| IO.userError "Winner differs from the earliest minimizing descriptor"
      queries := queries + 1
  unless skipped && equalMinimaSeen do
    throw <| IO.userError "Missing an infeasible descriptor or tied minimum in the fixture"
  for (branch,expected) in [(DensityBranch.low1,48),(.high0,75)] do
    let answer := AtomicReplay.branchResultCounted unitEdgeCapacityOne branch 0 1
    unless answer.1.isNone && answer.2 == expected do
      throw <| IO.userError "Unexpected zero-descriptor result or operation charge"
  IO.println s!"Full counted scan returned empty with charges 48 and 75. {queries} branch queries passed, including rejected descriptors and equal minimizing scores."

#eval check
end Paper2.OracleReplayChecks
