import Paper2.MatchingIndexSolver

namespace Paper2.MatchingInitializationChecks

private def twoEdges : CompactInstance 4 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨2,3,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := by decide

private def threeEdges : CompactInstance 6 where
  support := [⟨3,5,by decide,1,by decide⟩,⟨1,4,by decide,1,by decide⟩,⟨0,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := by decide

private def singletonCase : CompactInstance 3 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := by decide

private def singleEdge : CompactInstance 2 where
  support := [⟨0,1,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := by decide

private def seedBits {n : Nat} (G : CompactInstance n) : Option (List Bool × List Int) :=
  (MatchingSeed.run G (degreeRead (degreeVector G))).value.map
    fun (U,ys) => ((List.finRange n).map (OracleRAM.shoreValue U),ys)

private def legacyBits {n : Nat} (G : CompactInstance n) : Option (List Bool × List Int) :=
  (UnitCost.witness G (degreeRead (degreeVector G))).value.map
    fun (U,ys) => ((List.finRange n).map U,ys)

private def outcome {n : Nat} {G : CompactInstance n} (r : DensityResult G) :
    (Int × Int) × Option (List Bool × List Int) :=
  (((densityResultFraction r).numerator,(densityResultFraction r).denominator),
   (densityResultWitness r).map (fun (u,ys) => ((List.finRange n).map u,ys)))

private def check {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do throw <| IO.userError s!"{label}: actual {repr actual}, expected {repr expected}"
  IO.println s!"PASS {label} {repr actual}"

private def checks : IO Unit := do
  let corrected := some ([true,false,true,false],([0,1] : List Int))
  let historical := some ([true,true,true,false],([0] : List Int))
  check "matching seed" (seedBits twoEdges) corrected
  check "checkpoint 13 seed" (legacyBits twoEdges) historical
  check "first two records in supplied order" (seedBits threeEdges) (some ([false,true,false,true,false,false],[0,1]))
  check "singleton candidate" (seedBits singletonCase) (some ([false,true,false],[1,1]))
  check "Q=1" (seedBits singleEdge) none
  let active : Active twoEdges := by unfold Active; decide
  let r := MatchingSeed.countedDensitySolver twoEdges active
  check "complete matching density" (outcome r.value) ((2,2),corrected)
  check "historical matching density" (outcome (FirstEndpointRAM.countedDensitySolver twoEdges active).value) ((2,2),historical)
  let i := MatchingSeed.activeIndex twoEdges active
  let v := match i.value.witness with | .vertex w => some w.val | .pair .. => none
  check "active index degree tie" (v,i.value.value.numerator,i.value.value.denominator) (some 0,1,1)
  let input : CapacityInput 4 := ⟨twoEdges.support,twoEdges.support_simple,twoEdges.capacity,twoEdges.capacity_pos⟩
  let general := MatchingSeed.generalIndex input
  let gv := match general.value with
    | .edgeless _ => none
    | .nonempty _ _ ans => match ans.witness with | .vertex w => some w.val | .pair .. => none
  check "general index degree tie" (gv,(capacityIndexFraction general.value).numerator,(capacityIndexFraction general.value).denominator) (some 0,1,1)
  IO.println "ALL MATCHING INITIALIZATION CHECKS PASSED"

#eval checks
end Paper2.MatchingInitializationChecks
