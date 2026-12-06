import Paper2.FirstEndpointSolverCost
import Paper2.StoredDensityMainBound

/-!
Focused execution checks for the manuscript's first-eligible L1 endpoint edge.
The old implementation remains a reference for literal fractions, shores,
emptiness and winning candidate positions. Count lists are allowed to change
precisely when the corrected L1 candidate is selected. These finite executions
support correspondence; universal claims are proved in the project modules.
-/

namespace Paper2.FirstEndpointExecutionChecks

open OracleRAM

def weightedEdge (q f : Nat) (hq : 0 < q) (hf : 0 < f) : CompactInstance 2 where
  support := [⟨0,1,by decide,q,hq⟩]
  support_nonempty := by simp
  support_simple := by simp
  capacity := fun _ => f
  capacity_pos := fun _ => hf

theorem weighted_edge_active (q f : Nat) (hq : 0 < q) (hf : 0 < f) (hfq : f ≤ q) :
    Active (weightedEdge q f hq hf) := by
  intro v
  have hv : v = 0 ∨ v = 1 := by omega
  rcases hv with rfl | rfl <;> simpa [weightedEdge, vertexDegree] using hfq

def triangle (q f : Nat) (hq : 0 < q) (hf : 0 < f) : CompactInstance 3 where
  support := [⟨0,1,by decide,q,hq⟩,⟨0,2,by decide,q,hq⟩,⟨1,2,by decide,q,hq⟩]
  support_nonempty := by simp
  support_simple := by
    change ([(0,1),(0,2),(1,2)] : List (Fin 3 × Fin 3)).Nodup
    decide
  capacity := fun _ => f
  capacity_pos := fun _ => hf

def orderedStar : CompactInstance 3 where
  support := [⟨0,1,by decide,2,by decide⟩,⟨0,2,by decide,3,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun v => if v = 1 then 2 else 3
  capacity_pos := by decide

theorem ordered_star_active : Active orderedStar := by unfold Active; decide

def prefixFixture : CompactInstance 4 where
  support := [⟨0,1,by decide,2,by decide⟩,⟨0,2,by decide,1,by decide⟩,
    ⟨1,3,by decide,2,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun v => if v = 0 ∨ v = 3 then 2 else 1
  capacity_pos := by decide

theorem prefix_fixture_active : Active prefixFixture := by unfold Active; decide

def oneCrossing : CompactInstance 2 where
  support := [⟨0,1,by decide,3,by decide⟩]
  support_nonempty := by simp
  support_simple := by simp
  capacity := fun v => if v = 0 then 1 else 3
  capacity_pos := by decide

theorem one_crossing_active : Active oneCrossing := by unfold Active; decide

def branches : List DensityBranch := [.low0,.low1,.high0,.high1]

def branchName : DensityBranch → String
  | .low0 => "L0"
  | .low1 => "L1"
  | .high0 => "H0"
  | .high1 => "H1"

def shoreBits {n : Nat} (U : Shore n) : List Bool := (List.finRange n).map U

structure Fingerprint where
  numerator : Int
  denominator : Int
  empty : Bool
  shore : List Bool
  counts : List Int
  deriving BEq, Repr

def fingerprint {n : Nat} {G : CompactInstance n} (r : DensityResult G) : Fingerprint :=
  match r with
  | .empty => ⟨0,1,true,[],[]⟩
  | .attained value U ys _ _ =>
      ⟨value.numerator,value.denominator,false,shoreBits U,ys⟩

def sameSignature (a b : Fingerprint) : Bool :=
  a.numerator == b.numerator && a.denominator == b.denominator &&
    a.empty == b.empty && a.shore == b.shore

def requireCheck (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- A deliberately direct finite-list reference for the manuscript L1 row. -/
def firstEdgeReference : List Int → List Int
  | [] => []
  | q :: qs => (q-1) :: qs

def countsWithin (ys qs : List Int) : Bool :=
  ys.length == qs.length && (ys.zip qs).all (fun p => 0 ≤ p.1 && p.1 ≤ p.2)

structure OriginInfo where
  previous : Nat
  corrected : Nat
  source : String
  deriving Repr

/-- Ghost origins are evaluated only by this test, not charged as solver work. -/
def origins {n : Nat} (G : CompactInstance n) (ha : Active G) : OriginInfo :=
  let degrees := degreeRead (degreeVector G)
  let hd := degree_vector_correct G
  let solve := executableBranchSolver G ha
  let hs := executable_branch_solver_contract G ha
  match hp : initialUnitWitnessFromDegrees G degrees with
  | none => ⟨0,0,"empty"⟩
  | some p =>
      let base := candidateFromAdmissible G p.1 p.2
        (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1
      let oldCandidates := Paper2.completedCandidates G ha degrees hd solve hs
      let newCandidates := FirstEndpointGlobal.completedCandidates G ha degrees hd solve hs
      let oldOrigin := (FirstEndpointGlobal.selectWithOrigin base 0 1 oldCandidates).2
      let newOrigin := (FirstEndpointGlobal.selectWithOrigin base 0 1 newCandidates).2
      let branchLabels := branches.filterMap (fun j => (solve j).map (fun _ => branchName j))
      let h2Labels := if (solvedH2Candidate G degrees hd).isSome then ["H2"] else []
      let labels := "initial" :: (branchLabels ++ h2Labels)
      ⟨oldOrigin,newOrigin,(labels[newOrigin]?).getD "missing"⟩

structure Totals where
  fixtures : Nat := 0
  globalSignatures : Nat := 0
  winningOrigins : Nat := 0
  changedFinalL1Counts : Nat := 0
  unchangedFinalCounts : Nat := 0
  branchComparisons : Nat := 0
  emptyBranches : Nat := 0
  successfulBranches : Nat := 0
  l1Branches : Nat := 0
  changedLocalL1Counts : Nat := 0
  unchangedOtherCandidates : Nat := 0
  localChargeChecks : Nat := 0
  globalChargeChecks : Nat := 0
  targetedLocalChecks : Nat := 0
  deriving Repr

def Totals.combine (a b : Totals) : Totals where
  fixtures := a.fixtures+b.fixtures
  globalSignatures := a.globalSignatures+b.globalSignatures
  winningOrigins := a.winningOrigins+b.winningOrigins
  changedFinalL1Counts := a.changedFinalL1Counts+b.changedFinalL1Counts
  unchangedFinalCounts := a.unchangedFinalCounts+b.unchangedFinalCounts
  branchComparisons := a.branchComparisons+b.branchComparisons
  emptyBranches := a.emptyBranches+b.emptyBranches
  successfulBranches := a.successfulBranches+b.successfulBranches
  l1Branches := a.l1Branches+b.l1Branches
  changedLocalL1Counts := a.changedLocalL1Counts+b.changedLocalL1Counts
  unchangedOtherCandidates := a.unchangedOtherCandidates+b.unchangedOtherCandidates
  localChargeChecks := a.localChargeChecks+b.localChargeChecks
  globalChargeChecks := a.globalChargeChecks+b.globalChargeChecks
  targetedLocalChecks := a.targetedLocalChecks+b.targetedLocalChecks

/-- Exercise the actual counted branch assembly on every branch of a fixture. -/
def checkBranch {n : Nat} (fixture : String) (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) : IO Totals := do
  let name := s!"{fixture}/{branchName j}"
  let models := DensityRAM.concreteResidualModel G
  let solve := StoredDensityRAM.measuredBranches G ha models
  let hs := StoredDensityRAM.measured_branches_correct G ha models
  let run := solve j
  let previous := GlobalCost.branchCandidate G ha solve hs j
  let corrected := FirstEndpointRAM.branchCandidate G ha solve hs j
  requireCheck (corrected.operations ≤ run.operations+8*n+45*G.support.length+25)
    s!"FAIL {name}: local reconstruction exceeded U08's exact linear budget"
  match previous.value,corrected.value with
  | none,none =>
      requireCheck run.value.isNone s!"FAIL {name}: successful shore lost both candidates"
      requireCheck (corrected.operations == run.operations+1)
        s!"FAIL {name}: empty branch charge"
      IO.println s!"PASS {name}: absent; preserved availability; local charge1"
      return { branchComparisons := 1, emptyBranches := 1, localChargeChecks := 1 }
  | some oldCandidate,some newCandidate =>
      let oldPrint := fingerprint oldCandidate.result
      let newPrint := fingerprint newCandidate.result
      let qs := graphIntegerCapacities G.support newCandidate.shore
      requireCheck (sameSignature oldPrint newPrint)
        s!"FAIL {name}: literal fraction or selected shore changed"
      requireCheck (newCandidate.counts == FirstEndpoint.counts G j newCandidate.shore)
        s!"FAIL {name}: actual counted branch did not use the corrected constructor"
      requireCheck (countsWithin newCandidate.counts qs)
        s!"FAIL {name}: count length or coordinate bound"
      requireCheck (newCandidate.counts.sum == branchSelectedTotal G j newCandidate.shore)
        s!"FAIL {name}: selected boundary total changed"
      let changed := oldCandidate.counts != newCandidate.counts
      match j with
      | .low1 =>
          requireCheck (!qs.isEmpty && newCandidate.counts == firstEdgeReference qs)
            s!"FAIL {name}: first eligible crossing edge was not selected"
      | .low0 | .high0 | .high1 =>
          requireCheck (oldPrint == newPrint)
            s!"FAIL {name}: an unchanged endpoint constructor changed"
      IO.println s!"PASS {name}: shore={reprStr newPrint.shore}; literal=({newPrint.numerator},{newPrint.denominator}); old_counts={reprStr oldPrint.counts}; first_counts={reprStr newPrint.counts}; local={corrected.operations-run.operations}; bound={8*n+45*G.support.length+25}"
      return {
        branchComparisons := 1
        successfulBranches := 1
        l1Branches := if j = .low1 then 1 else 0
        changedLocalL1Counts := if changed then 1 else 0
        unchangedOtherCandidates := if j ≠ .low1 then 1 else 0
        localChargeChecks := 1
      }
  | _,_ => throw (IO.userError s!"FAIL {name}: branch candidate availability changed")

def checkFixture {n : Nat} (name : String) (G : CompactInstance n) (ha : Active G)
    (expectedScore : Rat) (expectedSource : String)
    (expectedCounts : Option (List Int × List Int) := none) : IO Totals := do
  let previous := StoredDensityRAM.countedDensitySolver G ha
  let corrected := FirstEndpointRAM.countedDensitySolver G ha
  let oldPrint := fingerprint previous.value
  let newPrint := fingerprint corrected.value
  let origin := origins G ha
  requireCheck (sameSignature oldPrint newPrint)
    s!"FAIL {name}: global literal N,D, shore or emptiness changed"
  requireCheck (origin.previous == origin.corrected && origin.source == expectedSource)
    s!"FAIL {name}: winning origin changed or differs from expected source {expectedSource}"
  requireCheck (densityFractionValue (densityResultFraction corrected.value) == expectedScore)
    s!"FAIL {name}: unexpected global optimum"
  requireCheck (corrected.operations ≤ StoredDensityRAM.compositionBudget G
    (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4)))
    s!"FAIL {name}: global composition budget exceeded"
  requireCheck (corrected.operations ≤
    864000000000*incidenceDimension G*(incidenceDimension G).log2*
      OracleRAM.exactAtomicFamilyCarrier n G.support.length*
      (n+3)^3*(G.support.length+n)^2)
    s!"FAIL {name}: displayed main operation bound exceeded"
  if origin.source != "L1" then
    requireCheck (oldPrint == newPrint)
      s!"FAIL {name}: counts changed although L1 was not the winning origin"
  else
    match corrected.value with
    | .empty => throw (IO.userError s!"FAIL {name}: L1 origin reported for empty result")
    | .attained _ U ys _ _ =>
        requireCheck (ys == firstEdgeReference (graphIntegerCapacities G.support U))
          s!"FAIL {name}: winning L1 witness is not the actual first-edge vector"
  match expectedCounts with
  | none => pure ()
  | some (oldCounts,newCounts) =>
      requireCheck (oldPrint.counts == oldCounts && newPrint.counts == newCounts)
        s!"FAIL {name}: expected explicit predecessor/corrected counts"
  let changed := oldPrint.counts != newPrint.counts
  IO.println s!"PASS GLOBAL {name}: source={origin.source}; origin={origin.corrected}; literal=({newPrint.numerator},{newPrint.denominator}); shore={reprStr newPrint.shore}; old_counts={reprStr oldPrint.counts}; new_counts={reprStr newPrint.counts}; previous_operations={previous.operations}; corrected_operations={corrected.operations}"
  let mut totals : Totals := {
    fixtures := 1
    globalSignatures := 1
    winningOrigins := if newPrint.empty then 0 else 1
    changedFinalL1Counts := if changed then 1 else 0
    unchangedFinalCounts := if changed then 0 else 1
    globalChargeChecks := 1
  }
  for j in branches do
    totals := totals.combine (← checkBranch name G ha j)
  return totals

def starCenter : Shore 3 := fun v => v == 0
def prefixShore : Shore 4 := fun v => v == 0 || v == 1
def oneCrossingShore : Shore 2 := fun v => v == 0

/-- A local check independent of which shore a complete branch selects. -/
def checkLocal {n : Nat} (name : String) (G : CompactInstance n) (ha : Active G)
    (U : Shore n) (hU : BranchDomain G .low1 U)
    (expectedOld expectedNew : List Int) (expectedN expectedD : Int) : IO Totals := do
  let table : Vector Bool n := Vector.ofFn U
  let query := StoredShoreCost.query table
  have hquery : shoreValue query = U := by
    funext v
    simp [query, table, StoredShoreCost.query, StoredShoreCost.read, shoreValue]
  let corrected := FirstEndpointCost.reconstruct G ha .low1 query (by rw [hquery]; exact hU)
  let previous := branchWitnessCounts G .low1 U
  requireCheck (previous == expectedOld && corrected.value.counts == expectedNew)
    s!"FAIL LOCAL {name}: first-edge counts"
  requireCheck (corrected.value.value.numerator == expectedN &&
    corrected.value.value.denominator == expectedD)
    s!"FAIL LOCAL {name}: literal output fraction"
  requireCheck (countsWithin corrected.value.counts (graphIntegerCapacities G.support U))
    s!"FAIL LOCAL {name}: coordinate alignment or multiplicity bounds"
  requireCheck (corrected.operations ≤ 8*n+45*G.support.length+25)
    s!"FAIL LOCAL {name}: linear charge"
  IO.println s!"PASS LOCAL {name}: boundary={reprStr (graphIntegerCapacities G.support U)}; old_counts={reprStr previous}; new_counts={reprStr corrected.value.counts}; literal=({expectedN},{expectedD}); local={corrected.operations}"
  return { targetedLocalChecks := 1, localChargeChecks := 1 }

def runAll : IO Unit := do
  let mut totals : Totals := {}
  totals := totals.combine (← checkFixture "empty_single_unit_edge"
    (weightedEdge 1 1 (by decide) (by decide))
    (weighted_edge_active 1 1 (by decide) (by decide) (by decide)) 0 "empty")
  totals := totals.combine (← checkFixture "two_copies_unit_capacity_H2"
    (weightedEdge 2 1 (by decide) (by decide))
    (weighted_edge_active 2 1 (by decide) (by decide) (by decide)) 2 "initial")
  totals := totals.combine (← checkFixture "unweighted_triangle_L0"
    (triangle 1 1 (by decide) (by decide)) (by unfold Active; decide) 3 "L0")
  totals := totals.combine (← checkFixture "weighted_triangle_strict_L1"
    (triangle 2 2 (by decide) (by decide)) (by unfold Active; decide) (5/3) "L1"
    (some ([2,1],[1,2])))
  totals := totals.combine (← checkFixture "ordered_star_initial_tie" orderedStar
    ordered_star_active (4/3) "initial" (some ([1,3],[1,3])))
  totals := totals.combine (← checkFixture "noncrossing_prefix_zero_first" prefixFixture
    prefix_fixture_active 2 "L0")
  totals := totals.combine (← checkLocal "noncrossing_prefix_and_multiplicity_one"
    prefixFixture prefix_fixture_active prefixShore (by decide) [1,1] [0,2] 8 4)
  totals := totals.combine (← checkLocal "prior_star_first_edge_correction"
    orderedStar ordered_star_active starCenter (by decide) [2,2] [1,3] 8 6)
  totals := totals.combine (← checkLocal "single_crossing_edge"
    oneCrossing one_crossing_active oneCrossingShore (by decide) [2] [2] 4 2)
  requireCheck (totals.fixtures == 6 && totals.globalSignatures == 6 &&
    totals.winningOrigins == 5 && totals.branchComparisons == 24 &&
    totals.localChargeChecks == 27 && totals.globalChargeChecks == 6 &&
    totals.targetedLocalChecks == 3)
    "FAIL expected fixture, branch, origin or cost coverage totals"
  requireCheck (totals.emptyBranches > 0 && totals.successfulBranches > 0 &&
    totals.changedFinalL1Counts == 1 && totals.unchangedFinalCounts == 5 &&
    totals.changedLocalL1Counts > 0 && totals.unchangedOtherCandidates > 0)
    "FAIL missing correction, empty-case or unchanged-endpoint coverage"
  IO.println s!"SUMMARY {reprStr totals}"
  IO.println "ALL FIRST-ELIGIBLE L1 CORRESPONDENCE, PRESERVATION AND COST EXECUTION CHECKS PASSED"

#eval runAll

end Paper2.FirstEndpointExecutionChecks
