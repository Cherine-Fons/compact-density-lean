import Paper2.OracleOperationCost

/-!
Explicit RAM charges for list membership, finite reindexing, lifted-shore reads,
and branch scalar evaluation. Input capacity cells are RAM reads. Costs are
ghost accounting; the first component is the implemented mathematical result.
Every linear scan below charges each actual list cell. In particular, no idxOf,
vertex degree, or recovered-shore lookup is treated as a unit-cost graph oracle.
-/

namespace Paper2
namespace OracleRAM

abbrev CountedShore (n : Nat) := Fin n → Bool × Nat

def shoreValue {n : Nat} (U : CountedShore n) : Shore n := fun v => (U v).1

def indexCounted [BEq α] (x : α) : List α → Nat × Nat
  | [] => (0, 1)
  | a :: xs => if a == x then (0, 3) else
      let rest := indexCounted x xs
      (rest.1+1, rest.2+3)

theorem index_counted_value [BEq α] (x : α) (xs : List α) :
    (indexCounted x xs).1 = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.idxOf_cons]
    cases h : a == x <;> simp [indexCounted, h, ih]

theorem index_counted_bound [BEq α] (x : α) (xs : List α) :
    (indexCounted x xs).2 ≤ 3*xs.length+1 := by
  induction xs with
  | nil => simp [indexCounted]
  | cons a xs ih =>
    cases h : a == x <;> simp [indexCounted, h] <;> omega

def memberCounted [DecidableEq α] (x : α) : List α → Bool × Nat
  | [] => (false, 1)
  | a :: xs => if a = x then (true, 3) else
      let rest := memberCounted x xs
      (rest.1, rest.2+3)

theorem member_counted_value [DecidableEq α] (x : α) (xs : List α) :
    (memberCounted x xs).1 = decide (x ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = x
    · subst a; simp [memberCounted]
    · simp [memberCounted, h, Ne.symm h, ih]

theorem member_counted_bound [DecidableEq α] (x : α) (xs : List α) :
    (memberCounted x xs).2 ≤ 3*xs.length+1 := by
  induction xs with
  | nil => simp [memberCounted]
  | cons a xs ih =>
    by_cases h : a = x <;> simp [memberCounted, h] <;> omega

def contractedVertexCounted {n : Nat} (I O : List (Fin n)) (v : Fin n) :
    ContractVertex I O × Nat :=
  if hi : v ∈ I then (.source, (memberCounted v I).2+2)
  else if ho : v ∈ O then (.sink, (memberCounted v I).2+(memberCounted v O).2+3)
  else (.free ⟨v,hi,ho⟩, (memberCounted v I).2+(memberCounted v O).2+3)

theorem contracted_vertex_counted_value {n : Nat} (I O : List (Fin n)) (v : Fin n) :
    (contractedVertexCounted I O v).1 = contractRoutedVertex I O (.original v) := by
  simp only [contractedVertexCounted, contractRoutedVertex]
  split
  · rfl
  · split <;> rfl

theorem contracted_vertex_counted_bound {n : Nat} (I O : List (Fin n)) (v : Fin n) :
    (contractedVertexCounted I O v).2 ≤ 3*(I.length+O.length)+5 := by
  have hi := member_counted_bound v I
  have ho := member_counted_bound v O
  simp only [contractedVertexCounted]
  split
  · omega
  · split <;> omega

/-- A recovered shore read includes its actual membership tests and idxOf scan.
The contracted enumeration is captured once as E, not rebuilt inside the read. -/
def liftedShoreCounted {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O))
    (X : CountedShore E.vertices.length) : CountedShore n := fun v =>
  let contracted := contractedVertexCounted I O v
  let encoded := indexCounted contracted.1 E.vertices
  let answer := X (E.encode contracted.1)
  (answer.1, contracted.2+encoded.2+answer.2+2)

theorem lifted_shore_counted_value {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) (X : CountedShore E.vertices.length) :
    shoreValue (liftedShoreCounted I O E X) = liftShore I O (E.decodeShore (shoreValue X)) := by
  funext v
  simp [shoreValue, liftedShoreCounted, contracted_vertex_counted_value,
    liftShore, VertexEnumeration.decodeShore]

theorem lifted_shore_counted_bound {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) (X : CountedShore E.vertices.length)
    (D : Nat) (hX : ∀ v, (X v).2 ≤ D) (v : Fin n) :
    (liftedShoreCounted I O E X v).2 ≤ D+3*(I.length+O.length+E.vertices.length)+8 := by
  have hc := contracted_vertex_counted_bound I O v
  have he := index_counted_bound (contractedVertexCounted I O v).1 E.vertices
  have hx := hX (E.encode (contractedVertexCounted I O v).1)
  simp only [liftedShoreCounted]
  omega

def degreeCounted {n : Nat} (v : Fin n) : List (SupportEdge n) → Nat × Nat
  | [] => (0, 1)
  | e :: es =>
    let rest := degreeCounted v es
    ((if e.u = v ∨ e.v = v then e.multiplicity else 0)+rest.1, rest.2+8)

theorem degree_counted_value {n : Nat} (v : Fin n) (es : List (SupportEdge n)) :
    (degreeCounted v es).1 = vertexDegree es v := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [degreeCounted, vertexDegree] at *; exact ih

theorem degree_counted_operations {n : Nat} (v : Fin n) (es : List (SupportEdge n)) :
    (degreeCounted v es).2 = 8*es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [degreeCounted, ih]; omega

/-- Filter/map/sum fusion retains the exact shore sum and counts both the shore
read and the selected vertex's actual value computation. -/
def selectedSumCounted {n : Nat} (U : CountedShore n) (value : Fin n → Nat × Nat) :
    List (Fin n) → Nat × Nat
  | [] => (0, 1)
  | v :: vs =>
    let query := U v
    let rest := selectedSumCounted U value vs
    if query.1 then
      let a := value v
      (a.1+rest.1, query.2+a.2+rest.2+6)
    else (rest.1, query.2+rest.2+4)

theorem selected_sum_counted_value {n : Nat} (U : CountedShore n)
    (value : Fin n → Nat × Nat) (vs : List (Fin n)) :
    (selectedSumCounted U value vs).1 =
      ((vs.filter (shoreValue U)).map (fun v => (value v).1)).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases h : (U v).1 <;> simp [selectedSumCounted, shoreValue, h, ih]

theorem selected_sum_counted_bound {n : Nat} (U : CountedShore n)
    (value : Fin n → Nat × Nat) (vs : List (Fin n)) (D K : Nat)
    (hU : ∀ v, (U v).2 ≤ D) (hvalue : ∀ v, (value v).2 ≤ K) :
    (selectedSumCounted U value vs).2 ≤ vs.length*(D+K+6)+1 := by
  induction vs with
  | nil => simp [selectedSumCounted]
  | cons v vs ih =>
    have hu := hU v
    have hv := hvalue v
    cases h : (U v).1 <;> simp only [selectedSumCounted, h, Bool.false_eq_true,
      ite_true, ite_false, List.length_cons]
    all_goals simp only [Nat.add_mul, Nat.one_mul]; omega

def boundaryCounted {n : Nat} (U : CountedShore n) : List (SupportEdge n) → Nat × Nat
  | [] => (0, 1)
  | e :: es =>
    let a := U e.u
    let b := U e.v
    let rest := boundaryCounted U es
    ((if xor a.1 b.1 then e.multiplicity else 0)+rest.1, a.2+b.2+rest.2+8)

theorem boundary_counted_value {n : Nat} (U : CountedShore n) (es : List (SupportEdge n)) :
    (boundaryCounted U es).1 = boundaryMultiplicity es (shoreValue U) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [boundaryCounted, boundaryMultiplicity, edgeBoundaryCount, edgeCrosses, shoreValue, ih]

theorem boundary_counted_bound {n : Nat} (U : CountedShore n) (es : List (SupportEdge n))
    (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (boundaryCounted U es).2 ≤ es.length*(2*D+8)+1 := by
  induction es with
  | nil => simp [boundaryCounted]
  | cons e es ih =>
    have hu := hU e.u
    have hv := hU e.v
    simp only [boundaryCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def branchScalarsCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (U : CountedShore n) : (Int × Int) × Nat :=
  let s := selectedSumCounted U (fun v => (G.capacity v, 1)) (List.finRange n)
  let d := selectedSumCounted U (fun v => degreeCounted v G.support) (List.finRange n)
  let b := boundaryCounted U G.support
  let answer := match j with
    | .low0 => ((s.1 : Int)+(b.1 : Int)-1, (d.1 : Int)+1-(s.1 : Int))
    | .low1 => ((s.1 : Int)+(b.1 : Int)-2, (d.1 : Int)-(s.1 : Int))
    | .high0 => ((b.1 : Int)-(d.1 : Int), (s.1 : Int)-1)
    | .high1 => ((b.1 : Int)-(d.1 : Int)-2, (s.1 : Int))
  (answer, s.2+d.2+b.2+4*n+12)

theorem branch_scalars_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (U : CountedShore n) :
    (branchScalarsCounted G j U).1 = (branchC G j (shoreValue U), branchH G j (shoreValue U)) := by
  have hs := selected_sum_counted_value U (fun v => (G.capacity v, 1)) (List.finRange n)
  have hd := selected_sum_counted_value U (fun v => degreeCounted v G.support) (List.finRange n)
  have hb := boundary_counted_value U G.support
  simp only [degree_counted_value] at hd
  cases j <;> simp only [branchScalarsCounted, hs, hd, hb, branchC, branchH,
    branchS, branchD, branchB, shoreCapacity, shoreDegreeSum, selectedVertices]

def scalarBudget (n m D : Nat) : Nat :=
  2*n*(D+8*m+7)+m*(2*D+8)+4*n+15

theorem branch_scalars_counted_bound {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (U : CountedShore n) (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (branchScalarsCounted G j U).2 ≤ scalarBudget n G.support.length D := by
  have hs := selected_sum_counted_bound U (fun v => (G.capacity v, 1)) (List.finRange n)
    D 1 hU (fun _ => Nat.le_refl _)
  have hd := selected_sum_counted_bound U (fun v => degreeCounted v G.support) (List.finRange n)
    D (8*G.support.length+1) hU (by intro v; exact Nat.le_of_eq (degree_counted_operations v G.support))
  have hb := boundary_counted_bound U G.support D hU
  simp only [List.length_finRange] at hs hd
  have hmono := Nat.mul_le_mul_left n (show D+1+6 ≤ D+(8*G.support.length+1)+6 by omega)
  unfold branchScalarsCounted scalarBudget
  simp only [Nat.mul_add, Nat.mul_assoc] at *
  omega

def residualCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (U : CountedShore n) : Int × Nat :=
  let scalars := branchScalarsCounted G j U
  ((B : Int)*scalars.1.1-A*scalars.1.2, scalars.2+3)

theorem residual_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (U : CountedShore n) :
    (residualCounted G j A B U).1 = clearedResidual G j A B (shoreValue U) := by
  simp [residualCounted, branch_scalars_counted_value, clearedResidual]

theorem residual_counted_bound {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (U : CountedShore n) (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (residualCounted G j A B U).2 ≤ scalarBudget n G.support.length D+3 := by
  have h := branch_scalars_counted_bound G j U D hU
  exact Nat.add_le_add_right h 3

end OracleRAM
end Paper2
