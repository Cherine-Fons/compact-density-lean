import Paper2.FirstIndexGeneral

/-! Check the stored numerator, denominator and actual witness, including
parallel values represented by different unreduced integer pairs. -/
set_option autoImplicit false

namespace Paper2.FirstIndexExecutionChecks

def unitEdge : CompactInstance 2 where
  support := [⟨0,1,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by simp
  capacity := fun _ => 1
  capacity_pos := by decide

def forkGraph (equalRatios : Bool) : CompactInstance 3 where
  support := [⟨0,2,by decide,1,by decide⟩,⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun v => if equalRatios && v == 2 then 2 else 1
  capacity_pos := fun _ => by split <;> decide

def triangle : CompactInstance 3 where
  support := [⟨0,1,by decide,1,by decide⟩,⟨0,2,by decide,1,by decide⟩,
    ⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by simp
  support_simple := by decide
  capacity := fun _ => 1
  capacity_pos := by decide

def withIsolate : CapacityInput 4 where
  support := [⟨1,3,by decide,1,by decide⟩,⟨2,3,by decide,1,by decide⟩]
  support_simple := by decide
  capacity := fun v => if v == 3 then 5 else 3
  capacity_pos := by decide

def edgeless : CapacityInput 0 where
  support := []
  support_simple := by simp
  capacity := fun _ => 1
  capacity_pos := by decide

inductive Fingerprint where
  | vertex (v : Nat) (num den : Int)
  | pair (shore : List Bool) (counts : List Int) (num den : Int)
  | empty (num den : Int)
  deriving BEq, Repr

def readAnswer {n : Nat} {G : CompactInstance n} (r : IndexResult G) : Fingerprint :=
  match r.witness with
  | .vertex v => .vertex v.val r.value.numerator r.value.denominator
  | .pair U ys _ => .pair ((List.finRange n).map U) ys r.value.numerator r.value.denominator

def check (name : String) (actual expected : Fingerprint) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{name}: observed {repr actual}, expected {repr expected}")
  IO.println s!"PASS {name}: {repr actual}"

def activeCase {n : Nat} (name : String) (G : CompactInstance n) (ha : Active G)
    (expected : Fingerprint) : IO Unit := do
  let answer := FirstIndexRAM.solve G ha
  unless answer.operations ≤ indexArithmeticEnvelope n G.support.length do
    throw (IO.userError s!"{name}: operation bound exceeded")
  check name (readAnswer answer.value) expected

def generalCase {n : Nat} (name : String) (G : CapacityInput n) (expected : Fingerprint)
    (expectedPreparedSize : Nat) : IO Unit := do
  let run := FirstGeneralIndexRAM.solve G
  unless run.operations ≤ indexArithmeticEnvelope n G.support.length+44*(n+G.support.length+1) do
    throw (IO.userError s!"{name}: operation bound exceeded")
  let (size,actual) := match run.value with
    | .edgeless _ => let f := capacityIndexFraction run.value
                     (0,Fingerprint.empty f.numerator f.denominator)
    | .nonempty P _ r => (P.vertexCount,readAnswer r)
  unless size == expectedPreparedSize do throw (IO.userError s!"{name}: prepared size {size}")
  check name actual expected

def run : IO Unit := do
  activeCase "single edge, two equal degrees, empty density" unitEdge
    (by unfold Active; decide) (.vertex 0 1 1)
  activeCase "fork, all degrees tie, degree equals density" (forkGraph true)
    (by unfold Active; decide) (.vertex 0 1 1)
  activeCase "fork, unique last degree maximum" (forkGraph false)
    (by unfold Active; decide) (.vertex 2 2 1)
  activeCase "triangle, strict density winner" triangle
    (by unfold Active; decide) (.pair [true,true,true] [] 6 2)
  generalCase "clipped fork, initial isolate removed, three tied ratios" withIsolate
    (.vertex 0 1 1) 3
  generalCase "edgeless, no prepared vertex" edgeless (.empty 0 1) 0
  let G := forkGraph true
  let order : List (Fin 3) := [2,1,0]
  let table := (DegreeCost.build G).value
  unless (IndexDegreeCost.scan G table order).value == some 2 do
    throw (IO.userError "supplied custom order was lost")
  IO.println "PASS reversed supplied order: vertex 2, the first in [2,1,0]"
  IO.println "ALL ORDERED INDEX EXECUTION CHECKS PASSED"

#eval run

end Paper2.FirstIndexExecutionChecks
