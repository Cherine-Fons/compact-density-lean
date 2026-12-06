import Paper2.FractionalDegree
import Paper2.DegreeCache
import Paper2.OutputContract

/-!
An actual integer-cross-product vertex scan for the fractional degree term.
The semantic ratio maximum is defined independently in FractionalDegree.
This module makes no assertion equating that degree term, or a later maximum
with density, with the genuine fractional coloring optimum.
-/

namespace Paper2

def degreeScanFrom {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat) :
    List (Fin n) → Option (Fin n)
  | [] => none
  | a :: rest =>
    match degreeScanFrom G degrees rest with
    | none => some a
    | some b =>
      if (degrees b : Int)*(G.capacity a : Int) ≤
          (degrees a : Int)*(G.capacity b : Int) then some a else some b

theorem cached_degree_cross_comparison {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (a b : Fin n) :
    ((degrees a : Int)*(G.capacity b : Int) ≤
      (degrees b : Int)*(G.capacity a : Int)) ↔
      vertexDegreeRatio G a ≤ vertexDegreeRatio G b := by
  rw [hd a, hd b]
  exact (positive_fractions_le_iff _ _ _ _
    (by have := G.capacity_pos a; omega)
    (by have := G.capacity_pos b; omega)).symm

theorem degree_scan_refines {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (vs : List (Fin n)) :
    degreeScanFrom G degrees vs = firstRatioMaximum (vertexDegreeRatio G) vs := by
  induction vs with
  | nil => rfl
  | cons a rest ih =>
    simp only [degreeScanFrom, firstRatioMaximum, ih]
    cases firstRatioMaximum (vertexDegreeRatio G) rest with
    | none => rfl
    | some b => simp only [cached_degree_cross_comparison G degrees hd b a]

theorem degree_scan_exists {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v) :
    ∃ v, degreeScanFrom G degrees (List.finRange n) = some v := by
  rw [degree_scan_refines G degrees hd]
  exact degree_best_vertex_exists G

def degreeWinnerFrom {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v) : Fin n :=
  match h : degreeScanFrom G degrees (List.finRange n) with
  | none => False.elim (by obtain ⟨v,hv⟩ := degree_scan_exists G degrees hd; rw [h] at hv; contradiction)
  | some v => v

theorem degree_winner_from_selected {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v) :
    degreeScanFrom G degrees (List.finRange n) = some (degreeWinnerFrom G degrees hd) := by
  unfold degreeWinnerFrom
  split
  · rename_i h
    obtain ⟨v,hv⟩ := degree_scan_exists G degrees hd
    rw [h] at hv
    contradiction
  · assumption

theorem degree_winner_from_value {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v) :
    vertexDegreeRatio G (degreeWinnerFrom G degrees hd) = degreeBound G := by
  have h := degree_winner_from_selected G degrees hd
  rw [degree_scan_refines G degrees hd] at h
  exact (degree_bound_of_best_vertex G _ h).symm

def degreeFractionFrom {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (v : Fin n) : DensityFraction where
  numerator := degrees v
  denominator := G.capacity v
  numerator_nonneg := by omega
  denominator_pos := by have := G.capacity_pos v; omega

theorem degree_fraction_from_value {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (v : Fin n) :
    densityFractionValue (degreeFractionFrom G degrees v) = vertexDegreeRatio G v := by
  simp only [densityFractionValue, degreeFractionFrom, vertexDegreeRatio, hd]

namespace IndexDegreeCost
open UnitCost

/-- Each nonempty comparison charges four scalar reads, two products, the
comparison and option/loop bookkeeping. The recursive scan is evaluated once. -/
def scan {n : Nat} (G : CompactInstance n) (table : Vector Nat n) :
    List (Fin n) → Counted (Option (Fin n))
  | [] => ⟨none,1⟩
  | a :: rest =>
    let tail := scan G table rest
    match tail.value with
    | none => ⟨some a,tail.operations+2⟩
    | some b =>
      let left := (degreeRead table a : Int)*(G.capacity b : Int)
      let right := (degreeRead table b : Int)*(G.capacity a : Int)
      ⟨if right ≤ left then some a else some b,tail.operations+12⟩

theorem scan_refines {n : Nat} (G : CompactInstance n) (table : Vector Nat n)
    (vs : List (Fin n)) :
    (scan G table vs).value = degreeScanFrom G (degreeRead table) vs := by
  induction vs with
  | nil => rfl
  | cons a rest ih =>
    simp only [scan, degreeScanFrom, ← ih]
    cases (scan G table rest).value <;> rfl

theorem scan_operations {n : Nat} (G : CompactInstance n) (table : Vector Nat n)
    (vs : List (Fin n)) :
    (scan G table vs).operations ≤ 12*vs.length+1 := by
  induction vs with
  | nil => simp [scan]
  | cons a rest ih =>
    simp only [scan, List.length_cons]
    split <;> dsimp only <;> omega

/-- Extract the winning index from the counted scan; the impossible empty case
is discharged by a proof and has no run-time branch on a valid instance. -/
def winner {n : Nat} (G : CompactInstance n) (table : Vector Nat n)
    (hd : ∀ v, degreeRead table v = vertexDegree G.support v) : Counted (Fin n) :=
  let answer := scan G table (List.finRange n)
  match h : answer.value with
  | none => False.elim (by
      have he := scan_refines G table (List.finRange n)
      rw [h] at he
      obtain ⟨v,hv⟩ := degree_scan_exists G (degreeRead table) hd
      rw [← he] at hv
      contradiction)
  | some v => ⟨v,answer.operations+2*n+3⟩

theorem winner_refines {n : Nat} (G : CompactInstance n) (table : Vector Nat n)
    (hd : ∀ v, degreeRead table v = vertexDegree G.support v) :
    (winner G table hd).value = degreeWinnerFrom G (degreeRead table) hd := by
  unfold winner
  dsimp only
  split
  · rename_i h
    have he := scan_refines G table (List.finRange n)
    rw [h] at he
    obtain ⟨v,hv⟩ := degree_scan_exists G (degreeRead table) hd
    rw [← he] at hv
    contradiction
  · rename_i v hv
    have he := scan_refines G table (List.finRange n)
    rw [hv,degree_winner_from_selected G (degreeRead table) hd] at he
    exact Option.some.inj he

theorem winner_operations {n : Nat} (G : CompactInstance n) (table : Vector Nat n)
    (hd : ∀ v, degreeRead table v = vertexDegree G.support v) :
    (winner G table hd).operations = (scan G table (List.finRange n)).operations+2*n+3 := by
  unfold winner
  dsimp only
  split
  · rename_i h
    have he := scan_refines G table (List.finRange n)
    rw [h] at he
    obtain ⟨v,hv⟩ := degree_scan_exists G (degreeRead table) hd
    rw [← he] at hv
    contradiction
  · rfl

/-- Build one actual degree array, then perform the cross-product vertex scan. -/
def solve {n : Nat} (G : CompactInstance n) : Counted (Option (Fin n)) :=
  let table := DegreeCost.build G
  let answer := scan G table.value (List.finRange n)
  ⟨answer.value,table.operations+answer.operations+2*n+2⟩

theorem solve_refines {n : Nat} (G : CompactInstance n) :
    (solve G).value = degreeBestVertex G := by
  simp only [solve, DegreeCost.build_value, scan_refines]
  exact degree_scan_refines G (degreeRead (degreeVector G)) (degree_vector_correct G) _

theorem solve_operations {n : Nat} (G : CompactInstance n) :
    (solve G).operations ≤ 16*n+10*G.support.length+5 := by
  have h := scan_operations G (DegreeCost.build G).value (List.finRange n)
  simp only [List.length_finRange] at h
  simp only [solve, DegreeCost.build_operations]
  omega

theorem solve_operations_linear {n : Nat} (G : CompactInstance n) :
    (solve G).operations ≤ 20*(n+G.support.length+1) := by
  have h := solve_operations G
  omega

end IndexDegreeCost
end Paper2
