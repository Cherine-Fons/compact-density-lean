import Paper2.StoredDensitySolverCost
import Paper2.StoredWitnessReconstruction

/-!
Execution checks for the stored-shore facade. These checks compare literal
outputs and observe measured operations; universal claims are supplied by the
separate kernel-checked theorems. The L1 choice-order discrepancy is exercised
as an expected detected mismatch, not counted as first-edge correspondence.
-/
namespace Paper2.StoredWitnessExecutionChecks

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
  rcases hv with rfl | rfl <;> simpa [weightedEdge,vertexDegree] using hfq

def triangle : CompactInstance 3 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨0,2,by decide,1,by decide⟩,
    ⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := by decide

def orderedStar : CompactInstance 3 where
  support := [⟨0,1,by decide,2,by decide⟩,⟨0,2,by decide,3,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun v => if v = 1 then 2 else 3
  capacity_pos := by decide

theorem ordered_star_active : Active orderedStar := by unfold Active; decide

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

def candidateFingerprint {n : Nat} {G : CompactInstance n}
    (r : Option (DensityCandidate G)) : Option Fingerprint :=
  r.map (fun c => fingerprint c.result)

def requireCheck (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

structure Totals where
  fixtures : Nat := 0
  globalFingerprints : Nat := 0
  branchComparisons : Nat := 0
  emptyBranches : Nat := 0
  materializations : Nat := 0
  storedReadChecks : Nat := 0
  localChargeChecks : Nat := 0
  genericMaterializations : Nat := 0
  detectedChoiceDiscrepancies : Nat := 0
  deriving Repr

def Totals.combine (a b : Totals) : Totals where
  fixtures := a.fixtures+b.fixtures
  globalFingerprints := a.globalFingerprints+b.globalFingerprints
  branchComparisons := a.branchComparisons+b.branchComparisons
  emptyBranches := a.emptyBranches+b.emptyBranches
  materializations := a.materializations+b.materializations
  storedReadChecks := a.storedReadChecks+b.storedReadChecks
  localChargeChecks := a.localChargeChecks+b.localChargeChecks
  genericMaterializations := a.genericMaterializations+b.genericMaterializations
  detectedChoiceDiscrepancies := a.detectedChoiceDiscrepancies+b.detectedChoiceDiscrepancies

/-- Compare every actual successful branch before and after materialization;
also compare the complete locally reconstructed candidates. -/
def checkBranch {n : Nat} (fixture : String) (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) : IO Totals := do
  let name := s!"{fixture}/{branchName j}"
  let models := DensityRAM.concreteResidualModel G
  let oldSolver := DensityRAM.measuredBranches G ha models
  let newSolver := StoredDensityRAM.measuredBranches G ha models
  let oldRun := oldSolver j
  let newRun := newSolver j
  let oldCandidate := GlobalCost.branchCandidate G ha oldSolver
    (DensityRAM.measured_branches_correct G ha models) j
  let newCandidate := GlobalCost.branchCandidate G ha newSolver
    (StoredDensityRAM.measured_branches_correct G ha models) j
  requireCheck (candidateFingerprint oldCandidate.value == candidateFingerprint newCandidate.value)
    s!"FAIL {name}: complete local candidate changed"
  requireCheck (newCandidate.operations ≤ newRun.operations + 8*n + 45*G.support.length + 25)
    s!"FAIL {name}: local reconstruction exceeded linear budget"
  match oldRun.value,newRun.value with
  | none,none =>
    requireCheck (newRun.operations == oldRun.operations+1)
      s!"FAIL {name}: empty branch adapter charge"
    requireCheck newCandidate.value.isNone s!"FAIL {name}: absent branch produced candidate"
    IO.println s!"PASS {name}: absent; exact local output; adapter=1; local={newCandidate.operations-newRun.operations}"
    return { branchComparisons := 1, emptyBranches := 1, localChargeChecks := 1 }
  | some U,some V =>
    let sourceCosts := ((List.finRange n).map (fun v => (U v).2)).sum
    let materialized := StoredShoreCost.materialize U
    let exactMaterialization := sourceCosts+4*n+3
    requireCheck (shoreBits (shoreValue U) == shoreBits (shoreValue V))
      s!"FAIL {name}: stored shore membership changed"
    requireCheck ((List.finRange n).all (fun v => (V v).2 == 1))
      s!"FAIL {name}: stored membership is not a one-operation read"
    requireCheck (materialized.value.toArray.toList == shoreBits (shoreValue U))
      s!"FAIL {name}: actual stored vector differs from source shore"
    requireCheck (materialized.operations == exactMaterialization)
      s!"FAIL {name}: source query costs not charged exactly once"
    requireCheck (newRun.operations == oldRun.operations+exactMaterialization+1)
      s!"FAIL {name}: materialization missing from branch charge"
    requireCheck newCandidate.value.isSome s!"FAIL {name}: successful branch lost its candidate"
    IO.println s!"PASS {name}: shore={reprStr (shoreBits (shoreValue V))}; source_reads={sourceCosts}; materialization={exactMaterialization}; local={newCandidate.operations-newRun.operations}; bound={8*n+45*G.support.length+25}"
    return {
      branchComparisons := 1
      materializations := 1
      storedReadChecks := n
      localChargeChecks := 1
    }
  | _,_ => throw (IO.userError s!"FAIL {name}: branch emptiness changed")

def checkFixture {n : Nat} (name : String) (G : CompactInstance n) (ha : Active G)
    (expectedScore : Rat) : IO Totals := do
  let oldResult := DensityRAM.countedDensitySolver G ha
  let newResult := StoredDensityRAM.countedDensitySolver G ha
  let oldPrint := fingerprint oldResult.value
  let newPrint := fingerprint newResult.value
  requireCheck (oldPrint == newPrint) s!"FAIL {name}: complete global output changed"
  requireCheck (densityFractionValue (densityResultFraction newResult.value) == expectedScore)
    s!"FAIL {name}: unexpected global optimum"
  requireCheck (newResult.operations ≤ StoredDensityRAM.compositionBudget G
    (OracleRAM.residualOracleBudget n G.support.length) (100*(n+4)))
    s!"FAIL {name}: composed operation budget exceeded"
  IO.println s!"PASS GLOBAL {name}: {reprStr newPrint}; old_operations={oldResult.operations}; stored_operations={newResult.operations}"
  let mut totals : Totals := { fixtures := 1, globalFingerprints := 1 }
  for j in branches do
    totals := totals.combine (← checkBranch name G ha j)
  return totals

def zeroQuery : CountedShore 0 := fun v => Fin.elim0 v

def mixedQuery : CountedShore 4 := fun v => (v.val % 2 == 0, v.val*v.val+1)

def checkGenericMaterialization : IO Totals := do
  let empty := StoredShoreCost.materialize zeroQuery
  requireCheck (empty.value.toArray.size == 0 && empty.operations == 3)
    "FAIL generic zero-dimensional materialization"
  let mixed := StoredShoreCost.materialize mixedQuery
  requireCheck (mixed.value.toArray.toList == [true,false,true,false])
    "FAIL generic mixed-cost materialization bits"
  requireCheck (mixed.operations == 37)
    "FAIL generic mixed-cost exact sum: expected (1+2+5+10)+4*4+3"
  requireCheck ((List.finRange 4).all (fun v =>
    (StoredShoreCost.query mixed.value v).2 == 1))
    "FAIL generic mixed-cost stored reads"
  IO.println "PASS GENERIC: n=0 has 0 cells and charge3; n=4 source costs=[1,2,5,10], charge37, stored bits=[true,false,true,false], all stored reads1"
  return { genericMaterializations := 2, storedReadChecks := 4 }

def starCenter : Shore 3 := fun v => v == 0

theorem first_counts_admissible : CompactAdmissible orderedStar starCenter [1,3] := by
  refine ⟨⟨0, by decide⟩, ?_, by decide, by decide⟩
  change IntegerBoundaryBounds [1,3] [2,3]
  exact .cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)

/-- U20 is deliberately reported as a detected discrepancy. Both count vectors
are admissible and have the same exact literal fraction. -/
def checkChoiceDiscrepancy : IO Totals := do
  let table : Vector Bool 3 := Vector.ofFn starCenter
  let candidate := StoredWitnessReconstruction.reconstruct orderedStar ordered_star_active
    .low1 table (by decide)
  let firstCounts : List Int := [1,3]
  let firstFraction := fractionFromAdmissible orderedStar starCenter firstCounts first_counts_admissible
  requireCheck (candidate.value.counts == [2,2])
    "FAIL U20 expected established L1 allocator [2,2]"
  requireCheck (candidate.value.counts != firstCounts)
    "FAIL U20 choice-order mismatch unexpectedly absent"
  requireCheck (candidate.value.value.numerator == 8 && candidate.value.value.denominator == 6 &&
    firstFraction.numerator == 8 && firstFraction.denominator == 6)
    "FAIL U20 both constructions must retain the same literal fraction (8,6)"
  requireCheck (candidate.value.counts.sum == 4 && firstCounts.sum == 4 &&
    (candidate.value.counts.zip [2,3]).all (fun p => 0 ≤ p.1 && p.1 ≤ p.2) &&
    (firstCounts.zip [2,3]).all (fun p => 0 ≤ p.1 && p.1 ≤ p.2))
    "FAIL U20 established or first-edge counts lost their bounded target total"
  requireCheck (candidate.operations ≤ 8*3+45*2+25)
    "FAIL U20 local reconstruction budget"
  IO.println "EXPECTED DISCREPANCY U20: ordered boundary multiplicities=[2,3], L1 target4; established counts=[2,2], manuscript first-edge counts=[1,3]; both admissible; both literal fraction=(8,6). This is not a first-edge correspondence pass."
  return { detectedChoiceDiscrepancies := 1 }

def runAll : IO Unit := do
  let mut totals : Totals := {}
  totals := totals.combine (← checkFixture "single_unit_edge"
    (weightedEdge 1 1 (by decide) (by decide))
    (weighted_edge_active 1 1 (by decide) (by decide) (by decide)) 0)
  totals := totals.combine (← checkFixture "two_copies_unit_capacity_H2"
    (weightedEdge 2 1 (by decide) (by decide))
    (weighted_edge_active 2 1 (by decide) (by decide) (by decide)) 2)
  totals := totals.combine (← checkFixture "three_copies_capacity_two_nonintegral"
    (weightedEdge 3 2 (by decide) (by decide))
    (weighted_edge_active 3 2 (by decide) (by decide) (by decide)) (3/2))
  totals := totals.combine (← checkFixture "triangle_whole_shore" triangle
    (by unfold Active; decide) 3)
  totals := totals.combine (← checkFixture "ordered_star_2_3" orderedStar ordered_star_active (4/3))
  totals := totals.combine (← checkGenericMaterialization)
  totals := totals.combine (← checkChoiceDiscrepancy)
  requireCheck (totals.fixtures == 5 && totals.globalFingerprints == 5 &&
    totals.branchComparisons == 20 && totals.localChargeChecks == 20)
    "FAIL expected five complete outputs and all twenty branch/local checks"
  requireCheck (totals.emptyBranches > 0 && totals.materializations > 0 &&
    totals.genericMaterializations == 2 && totals.detectedChoiceDiscrepancies == 1)
    "FAIL missing edge-case or discrepancy coverage"
  IO.println s!"SUMMARY {reprStr totals}"
  IO.println "ALL STORED-SHORE REFINEMENT AND COST EXECUTION CHECKS PASSED; U20 REMAINS A DETECTED CHOICE-ORDER DISCREPANCY"

#eval runAll

end Paper2.StoredWitnessExecutionChecks
