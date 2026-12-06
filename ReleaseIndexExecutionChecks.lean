import Paper2.GeneralIndexCost

/-! Concrete regression checks for the computed index formula and witness
branch. These executions are not proofs of matching-polytope sufficiency. -/
namespace Paper2.IndexReleaseChecks

def weightedEdge (q f : Nat) (hq : 0<q) (hf : 0<f) : CompactInstance 2 where
  support := [⟨0,1,by decide,q,hq⟩]
  support_nonempty := by simp
  support_simple := by simp
  capacity := fun _ => f
  capacity_pos := fun _ => hf

theorem weighted_edge_active (q f : Nat) (hq : 0<q) (hf : 0<f) (hfq : f≤q) :
    Active (weightedEdge q f hq hf) := by
  intro v
  have hv : v=0 ∨ v=1 := by omega
  rcases hv with rfl | rfl <;> simpa [weightedEdge,vertexDegree] using hfq

def triangle (f : Nat) (hf : 0<f) : CompactInstance 3 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨0,2,by decide,1,by decide⟩,
    ⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => f
  capacity_pos := fun _ => hf

def isVertex {n : Nat} {G : CompactInstance n} : IndexWitness G → Bool
  | .vertex _ => true
  | .pair _ _ _ => false

def runActive {n : Nat} (name : String) (G : CompactInstance n) (ha : Active G)
    (expectedNumerator expectedDenominator : Int) (expectVertex : Bool) : IO Unit := do
  let answer := executableIndexSolver G ha
  if answer.value.numerator*expectedDenominator != expectedNumerator*answer.value.denominator ||
      isVertex answer.witness != expectVertex then
    throw (IO.userError s!"FAIL {name}: {answer.value.numerator}/{answer.value.denominator}, vertex={isVertex answer.witness}")
  IO.println s!"PASS {name}: exact {expectedNumerator}/{expectedDenominator}; vertex={expectVertex}"

def originalUnitEdge : CapacityInput 2 where
  support := [⟨0,1,by decide,1,by decide⟩]
  support_simple := by simp
  capacity := fun _ => 2
  capacity_pos := fun _ => by decide

def withIsolate : CapacityInput 3 where
  support := [⟨0,1,by decide,2,by decide⟩]
  support_simple := by simp
  capacity := fun v => if v=2 then 7 else 4
  capacity_pos := fun _ => by split <;> decide

def edgeless : CapacityInput 3 where
  support := []
  support_simple := by simp
  capacity := fun _ => 5
  capacity_pos := fun _ => by decide

def emptyVertices : CapacityInput 0 where
  support := []
  support_simple := by simp
  capacity := fun _ => 5
  capacity_pos := fun _ => by decide

def runGeneral {n : Nat} (name : String) (G : CapacityInput n)
    (expectedNumerator expectedDenominator : Int) (expectEmpty : Bool)
    (expectedPreparedVertices : Nat) : IO Unit := do
  let counted := GeneralIndexRAM.solve G
  let answer := counted.value
  let value := capacityIndexFraction answer
  let empty := capacityIndexReportsEdgeless answer
  let vertices := match answer with | .edgeless _ => 0 | .nonempty P _ _ => P.vertexCount
  if value.numerator*expectedDenominator != expectedNumerator*value.denominator ||
      empty != expectEmpty || vertices != expectedPreparedVertices then
    throw (IO.userError s!"FAIL {name}: {value.numerator}/{value.denominator}, edgeless={empty}, prepared vertices={vertices}")
  if counted.operations > indexArithmeticEnvelope n G.support.length+44*(n+G.support.length+1) then
    throw (IO.userError s!"FAIL {name}: instrumented operations exceed proved envelope")
  IO.println s!"PASS {name}: exact {expectedNumerator}/{expectedDenominator}; edgeless={empty}; prepared vertices={vertices}; charged operations={counted.operations}"

#eval runActive "unit edge: empty density, index formula one"
  (weightedEdge 1 1 (by decide) (by decide))
  (weighted_edge_active 1 1 (by decide) (by decide) (by decide)) 1 1 true
#eval runActive "two copies: tie prefers vertex"
  (weightedEdge 2 1 (by decide) (by decide))
  (weighted_edge_active 2 1 (by decide) (by decide) (by decide)) 2 1 true
#eval runActive "three copies: degree strictly dominates density"
  (weightedEdge 3 1 (by decide) (by decide))
  (weighted_edge_active 3 1 (by decide) (by decide) (by decide)) 3 1 true
#eval runActive "nonintegral exact index formula"
  (weightedEdge 3 2 (by decide) (by decide))
  (weighted_edge_active 3 2 (by decide) (by decide) (by decide)) 3 2 true
#eval runActive "triangle: pair strictly wins" (triangle 1 (by decide))
  (by unfold Active; decide) 3 1 false
#eval runActive "triangle degree capacities: tie" (triangle 2 (by decide))
  (by unfold Active; decide) 1 1 true
#eval runActive "201-bit multiplicity: compact degree maximum"
  (weightedEdge (2^200) 1 (by decide) (by decide))
  (weighted_edge_active (2^200) 1 (by decide) (by decide) (by decide)) (2^200) 1 true
#eval runGeneral "clipping changes density but index formula remains one" originalUnitEdge 1 1 false 2
#eval runGeneral "delete isolate and clip active vertices" withIsolate 1 1 false 2
#eval runGeneral "edgeless input" edgeless 0 1 true 0
#eval runGeneral "empty vertex set" emptyVertices 0 1 true 0

end Paper2.IndexReleaseChecks
