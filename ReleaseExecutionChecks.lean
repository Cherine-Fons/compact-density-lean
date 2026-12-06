import Paper2.ExecutableDensitySolver
import Paper2.StrongBranchComplexity

/-! Executable release checks, not substitutes for the universal proofs. The
large multiplicity case exercises compact input handling without copy expansion. -/
namespace Paper2.ReleaseChecks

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

def path : CompactInstance 3 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := fun _ => by decide

def runCase {n : Nat} (name : String) (G : CompactInstance n) (ha : Active G)
    (expectedNumerator expectedDenominator : Int) (expectedEmpty : Bool) : IO Unit := do
  let result := executableDensitySolver G ha
  let value := densityResultFraction result
  let empty := densityResultReportsEmpty result
  if value.numerator*expectedDenominator != expectedNumerator*value.denominator ||
      empty != expectedEmpty then
    throw (IO.userError s!"FAIL {name}: {value.numerator}/{value.denominator}, empty={empty}")
  let countLength := (densityResultWitness result).map (fun w => w.2.length)
  let valueBits := value.numerator.natAbs.log2+value.denominator.natAbs.log2+2
  IO.println s!"PASS {name}: exact {expectedNumerator}/{expectedDenominator}; empty={empty}; count-list length={countLength}; output magnitude bits={valueBits}"

#eval runCase "single unit edge: empty" (weightedEdge 1 1 (by decide) (by decide))
  (weighted_edge_active 1 1 (by decide) (by decide) (by decide)) 0 1 true
#eval runCase "two copies, unit capacities" (weightedEdge 2 1 (by decide) (by decide))
  (weighted_edge_active 2 1 (by decide) (by decide) (by decide)) 2 1 false
#eval runCase "three copies, unit capacities" (weightedEdge 3 1 (by decide) (by decide))
  (weighted_edge_active 3 1 (by decide) (by decide) (by decide)) 2 1 false
#eval runCase "nonintegral density" (weightedEdge 3 2 (by decide) (by decide))
  (weighted_edge_active 3 2 (by decide) (by decide) (by decide)) 3 2 false
#eval runCase "full capacities and discarded unit branch" (weightedEdge 2 2 (by decide) (by decide))
  (weighted_edge_active 2 2 (by decide) (by decide) (by decide)) 1 1 false
#eval runCase "triangle, whole-shore optimum" (triangle 1 (by decide))
  (by unfold Active; decide) 3 1 false
#eval runCase "triangle, degree capacities" (triangle 2 (by decide))
  (by unfold Active; decide) 1 1 false
#eval runCase "path and H2 singleton" path (by unfold Active; decide) 2 1 false
#eval runCase "201-bit compact multiplicity" (weightedEdge (2^200) 1 (by decide) (by decide))
  (weighted_edge_active (2^200) 1 (by decide) (by decide) (by decide)) 2 1 false

end Paper2.ReleaseChecks
