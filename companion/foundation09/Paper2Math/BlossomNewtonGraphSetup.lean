import Paper2Math.BlossomNewtonGraphCost

/-! Literal counted setup: one cached degree vector and vertex comparison scan,
and support-only length/logarithm computation for each iteration budget. -/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2.UnitCost
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph
open Paper2Math.WYZReal

def degreeSetup {n : Nat} (G : CompactInstance n) : Counted (StoredParameter × Fin n) :=
  let table := DegreeCost.build G
  let winner := IndexDegreeCost.winner G table.value (by
    rw [DegreeCost.build_value]
    exact degree_vector_correct G)
  let p : StoredParameter := ⟨degreeRead table.value winner.value,G.capacity winner.value,G.capacity_pos winner.value⟩
  ⟨(p,winner.value),table.operations+winner.operations+5⟩

theorem degree_setup_value {n : Nat} (G : CompactInstance n) :
    (degreeSetup G).value.1=base G ∧ (degreeSetup G).value.2=degreeVertex G := by
  simp only [degreeSetup,DegreeCost.build_value,IndexDegreeCost.winner_refines,base,degreeVertex]
  constructor <;> trivial

theorem degree_setup_operations {n : Nat} (G : CompactInstance n) :
    (degreeSetup G).operations≤16*n+10*G.support.length+11 := by
  have hs := IndexDegreeCost.scan_operations G (DegreeCost.build G).value (List.finRange n)
  simp only [List.length_finRange] at hs
  simp only [degreeSetup,DegreeCost.build_operations,IndexDegreeCost.winner_operations]
  omega

def standardFuelCounted {n : Nat} (G : CompactInstance n) : Counted Nat :=
  let size := BranchRAM.lengthCounted G.support
  let K := n+2*size.1+1
  let d := 2*K*K
  let lg := BranchRAM.log2Counted (9*d)
  ⟨4*(d+1)*(lg.1+1)+2,size.2+lg.2+20⟩

def acceleratedFuelCounted {n : Nat} (G : CompactInstance n) : Counted Nat :=
  let size := BranchRAM.lengthCounted G.support
  let K := n+2*size.1+1
  let lg := BranchRAM.log2Counted (9*K)
  ⟨4*(K+1)*(lg.1+1)+1,size.2+lg.2+15⟩

theorem standard_fuel_counted_value {n : Nat} (G : CompactInstance n) :
    (standardFuelCounted G).value=realIterationBound (WholeClass.dimension G) := by
  simp only [standardFuelCounted,BranchRAM.length_counted_value,BranchRAM.log2_counted_value,
    realIterationBound,DKNV.twoStepDimensionBound,DKNV.geometricDimensionBound,WholeClass.dimension]
  ring

theorem accelerated_fuel_counted_value {n : Nat} (G : CompactInstance n) :
    (acceleratedFuelCounted G).value=DKNVReal.acceleratedFuel (WholeClass.dimension G) := by
  simp only [acceleratedFuelCounted,BranchRAM.length_counted_value,BranchRAM.log2_counted_value,
    DKNVReal.acceleratedFuel,DKNV.twoStepDimensionBound,DKNV.geometricDimensionBound,WholeClass.dimension]
  ring

theorem standard_fuel_counted_operations {n : Nat} (G : CompactInstance n) :
    (standardFuelCounted G).operations≤100*(WholeClass.dimension G)^2 := by
  have hk := WholeClass.dimension_positive G
  have hm : G.support.length≤WholeClass.dimension G := by unfold WholeClass.dimension; omega
  have hl := Nat.log2_le_self (9*(2*WholeClass.dimension G*WholeClass.dimension G))
  simp only [standardFuelCounted,BranchRAM.length_counted_value,BranchRAM.length_counted_operations,
    BranchRAM.log2_counted_operations]
  change 2*G.support.length+1+(4*(9*(2*WholeClass.dimension G*WholeClass.dimension G)).log2+2)+20≤_
  nlinarith

theorem accelerated_fuel_counted_operations {n : Nat} (G : CompactInstance n) :
    (acceleratedFuelCounted G).operations≤60*WholeClass.dimension G := by
  have hk := WholeClass.dimension_positive G
  have hm : G.support.length≤WholeClass.dimension G := by unfold WholeClass.dimension; omega
  have hl := Nat.log2_le_self (9*WholeClass.dimension G)
  simp only [acceleratedFuelCounted,BranchRAM.length_counted_value,BranchRAM.length_counted_operations,
    BranchRAM.log2_counted_operations]
  change 2*G.support.length+1+(4*(9*WholeClass.dimension G).log2+2)+15≤_
  omega

/-- All setup work is polynomial in the support dimension, independent of the
capacity and multiplicity magnitudes. The deliberately loose square also
absorbs the logarithm setup for the standard route. -/
theorem setup_operations_bound {n : Nat} (G : CompactInstance n) :
    (degreeSetup G).operations+(standardFuelCounted G).operations+10≤150*(WholeClass.dimension G)^2 ∧
    (degreeSetup G).operations+(acceleratedFuelCounted G).operations+10≤150*(WholeClass.dimension G)^2 := by
  have hd := degree_setup_operations G
  have hs := standard_fuel_counted_operations G
  have ha := accelerated_fuel_counted_operations G
  have hk := WholeClass.dimension_positive G
  have hn : n≤WholeClass.dimension G := by unfold WholeClass.dimension; omega
  have hm : G.support.length≤WholeClass.dimension G := by unfold WholeClass.dimension; omega
  constructor <;> nlinarith

end Paper2Math.BlossomGraphCost
