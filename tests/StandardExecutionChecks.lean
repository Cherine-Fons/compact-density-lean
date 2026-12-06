import Paper2.StandardStrongSolver

/-!
Concrete execution checks of the Appendix A implementation against exhaustive
finite-shore reference searches. These IO assertions exercise compiled code;
they do not replace the universal kernel-checked correctness or cost proofs.
No test assumes a unique optimal shore or a particular tie-breaking order.
-/
namespace Paper2.StandardExecutionChecks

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

def triangle (f : Nat) (hf : 0 < f) : CompactInstance 3 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨0,2,by decide,1,by decide⟩,
    ⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => f
  capacity_pos := fun _ => hf

/-- The H0 branch needs two genuine standard updates before its terminal query. -/
def twoUpdateFixture : CompactInstance 4 where
  support := [⟨0,2,by decide,1,by decide⟩,⟨0,3,by decide,1,by decide⟩,
    ⟨1,2,by decide,1,by decide⟩,⟨1,3,by decide,2,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun v => if v = 0 ∨ v = 3 then 2 else 1
  capacity_pos := by decide

theorem two_update_active : Active twoUpdateFixture := by unfold Active; decide

def branches : List DensityBranch := [.low0,.low1,.high0,.high1]

def branchName : DensityBranch → String
  | .low0 => "L0"
  | .low1 => "L1"
  | .high0 => "H0"
  | .high1 => "H1"

def fields (p : StoredParameter) : Int × Nat := (p.numerator,p.denominator)

def shoreBits {n : Nat} (U : Shore n) : List Bool := (List.finRange n).map U

def requireCheck (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Deliberately simple exhaustive reference minimum; no flow or iteration. -/
def enumeratedMinimum (values : List Rat) : Option Rat :=
  values.foldl (fun best value => match best with
    | none => some value
    | some old => some (if value < old then value else old)) none

structure Totals where
  fixtures : Nat := 0
  branches : Nat := 0
  emptyBranches : Nat := 0
  nonemptyBranches : Nat := 0
  tiedOptima : Nat := 0
  nonintegralOptima : Nat := 0
  actualQueries : Nat := 0
  domainCandidates : Nat := 0
  maxUpdates : Nat := 0
  deriving Repr

def Totals.combine (a b : Totals) : Totals where
  fixtures := a.fixtures+b.fixtures
  branches := a.branches+b.branches
  emptyBranches := a.emptyBranches+b.emptyBranches
  nonemptyBranches := a.nonemptyBranches+b.nonemptyBranches
  tiedOptima := a.tiedOptima+b.tiedOptima
  nonintegralOptima := a.nonintegralOptima+b.nonintegralOptima
  actualQueries := a.actualQueries+b.actualQueries
  domainCandidates := a.domainCandidates+b.domainCandidates
  maxUpdates := max a.maxUpdates b.maxUpdates

/-- Every observed oracle answer is compared against every feasible shore. -/
def checkResidualQuery {n : Nat} (name : String) (G : CompactInstance n)
    (j : DensityBranch) (domain : List (Shore n)) (p : StoredParameter) :
    IO (Shore n × Int) := do
  match executableBranchResidual G j p.numerator p.denominator with
  | none => throw (IO.userError s!"FAIL {name}: missing oracle answer at {reprStr (fields p)}")
  | some U =>
    let r := clearedResidual G j p.numerator p.denominator U
    requireCheck (decide (BranchDomain G j U)) s!"FAIL {name}: infeasible oracle answer"
    requireCheck (domain.all (fun V => decide
      (r ≤ clearedResidual G j p.numerator p.denominator V)))
      s!"FAIL {name}: oracle value is not the enumerated residual minimum"
    return (U,r)

/-- Check literal ordinary resets between actual queries, and the final zero. -/
def checkOrdinaryTrace {n : Nat} (name : String) (G : CompactInstance n)
    (j : DensityBranch) (domain : List (Shore n)) :
    List StoredParameter → IO (StoredParameter × Shore n × Nat)
  | [] => throw (IO.userError s!"FAIL {name}: missing terminal query")
  | p :: rest => do
    let (U,r) ← checkResidualQuery name G j domain p
    match rest with
    | [] =>
      requireCheck (r == 0) s!"FAIL {name}: final query is not zero"
      return (p,U,0)
    | q :: tail =>
      requireCheck (r < 0) s!"FAIL {name}: nonterminal query is not negative"
      requireCheck (q.numerator == branchC G j U &&
        (q.denominator : Int) == branchH G j U)
        s!"FAIL {name}: next parameter is not literal (C,H)"
      requireCheck (q.value < p.value) s!"FAIL {name}: ordinary update did not strictly decrease"
      let (last,W,updates) ← checkOrdinaryTrace name G j domain (q :: tail)
      return (last,W,updates+1)

def checkBranch {n : Nat} (fixture : String) (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) : IO Totals := do
  let name := s!"{fixture}/{branchName j}"
  let domain := branchShores G j
  let expected := enumeratedMinimum (domain.map (branchRatio G j))
  let result := executableStandardBranchSolver G ha j
  let queries := standardBranchQueriesWithFuel executableCutEngine G ha j (standardBranchFuel G)
  requireCheck (queries.length ≤ standardBranchFuel G+1)
    s!"FAIL {name}: trace exceeds the proved fuel allowance"
  match expected,result with
  | none,none =>
    requireCheck (queries.map fields == [(0,1)])
      s!"FAIL {name}: absent branch queried beyond feasibility"
    requireCheck ((executableBranchResidual G j 0 1).isNone)
      s!"FAIL {name}: absent branch has a feasibility oracle answer"
    IO.println s!"PASS {name}: absent; candidates=0; queries=1; trace=[(0,1)]"
    return { branches := 1, emptyBranches := 1, actualQueries := 1 }
  | some optimum,some (answer,U) =>
    requireCheck (answer.value == optimum && branchRatio G j U == optimum)
      s!"FAIL {name}: solver disagrees with exhaustive rational minimum"
    requireCheck (decide (BranchDomain G j U)) s!"FAIL {name}: returned shore is infeasible"
    requireCheck (clearedResidual G j answer.numerator answer.denominator U == 0)
      s!"FAIL {name}: output shore has nonzero residual"
    let ties := (domain.filter (fun V => branchRatio G j V == optimum)).length
    let (seed,_) ← checkResidualQuery name G j domain zeroStoredParameter
    match queries with
    | zero :: initial :: tail =>
      requireCheck (fields zero == (0,1)) s!"FAIL {name}: first query is not feasibility at zero"
      requireCheck (initial.numerator == branchC G j seed+branchH G j seed &&
        (initial.denominator : Int) == branchH G j seed)
        s!"FAIL {name}: initial parameter is not literal (C+H,H)"
      requireCheck (initial.value == branchRatio G j seed+1)
        s!"FAIL {name}: initial value is not seed ratio plus one"
      let (last,W,updates) ← checkOrdinaryTrace name G j domain (initial :: tail)
      requireCheck (fields last == fields answer && shoreBits W == shoreBits U)
        s!"FAIL {name}: terminal query differs from literal solver output"
      requireCheck (updates > 0) s!"FAIL {name}: shifted start did not produce a genuine update"
      IO.println s!"PASS {name}: minimum={optimum}; stored={reprStr (fields answer)}; candidates={domain.length}; minimizers={ties}; updates={updates}; queries={queries.length}; trace={reprStr (queries.map fields)}; witness={reprStr (shoreBits U)}"
      return {
        branches := 1
        nonemptyBranches := 1
        tiedOptima := if ties > 1 then 1 else 0
        nonintegralOptima := if optimum.den != 1 then 1 else 0
        actualQueries := queries.length
        domainCandidates := domain.length
        maxUpdates := updates
      }
    | _ => throw (IO.userError s!"FAIL {name}: incomplete nonempty trace")
  | _,_ => throw (IO.userError s!"FAIL {name}: solver and exhaustive search disagree on emptiness")

def checkFixture {n : Nat} (name : String) (G : CompactInstance n) (ha : Active G) : IO Totals := do
  let mut totals : Totals := { fixtures := 1 }
  for j in branches do
    let result ← checkBranch name G ha j
    totals := totals.combine result
  return totals

def runAll : IO Unit := do
  let mut totals : Totals := {}
  let a ← checkFixture "single_unit_edge" (weightedEdge 1 1 (by decide) (by decide))
    (weighted_edge_active 1 1 (by decide) (by decide) (by decide))
  totals := totals.combine a
  let b ← checkFixture "two_copies_unit_capacity" (weightedEdge 2 1 (by decide) (by decide))
    (weighted_edge_active 2 1 (by decide) (by decide) (by decide))
  totals := totals.combine b
  let c ← checkFixture "three_copies_capacity_two" (weightedEdge 3 2 (by decide) (by decide))
    (weighted_edge_active 3 2 (by decide) (by decide) (by decide))
  totals := totals.combine c
  let d ← checkFixture "edge_full_capacity" (weightedEdge 2 2 (by decide) (by decide))
    (weighted_edge_active 2 2 (by decide) (by decide) (by decide))
  totals := totals.combine d
  let e ← checkFixture "triangle_unit_capacity" (triangle 1 (by decide))
    (by unfold Active; decide)
  totals := totals.combine e
  let f ← checkFixture "triangle_degree_capacity" (triangle 2 (by decide))
    (by unfold Active; decide)
  totals := totals.combine f
  let g ← checkFixture "two_update_graph" twoUpdateFixture two_update_active
  totals := totals.combine g
  requireCheck (totals.fixtures == 7 && totals.branches == 28)
    "FAIL coverage: expected seven fixtures and all four branches"
  requireCheck (totals.emptyBranches > 0 && totals.nonemptyBranches > 0)
    "FAIL coverage: missing empty or nonempty branch"
  requireCheck (totals.tiedOptima > 0 && totals.nonintegralOptima > 0)
    "FAIL coverage: missing tied or nonintegral optimum"
  requireCheck (totals.maxUpdates ≥ 2) "FAIL coverage: no run with two genuine updates"
  IO.println s!"SUMMARY {reprStr totals}"
  IO.println "ALL APPENDIX A EXECUTION CHECKS PASSED"

#eval runAll

end Paper2.StandardExecutionChecks
