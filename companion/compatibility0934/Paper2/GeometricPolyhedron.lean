import Paper2.RationalPolyhedralFace
import Paper2.GeometricSequence

/-! The exact normalized geometric-sum system from DKNV Appendix C.1.
Its feasible full-rank point is proved here. Bounded-coordinate extraction
is supplied separately by the integer-box pigeonhole argument. -/
namespace Paper2
namespace RationalFace

def differenceRow {n : Nat} (a b : Fin n → Int) : Fin n → Int := fun i => a i - 2 * b i

def negativeRow {n : Nat} (a : Fin n → Int) : Fin n → Int := fun i => -a i

theorem difference_row_value {n : Nat} (a b : Fin n → Int) (x : Point n) :
    dot (differenceRow a b) x = dot a x - 2 * dot b x := by
  have aux (xs : List (Fin n)) :
      (xs.map (fun i => ((a i - 2 * b i : Int) : Rat) * x i)).sum =
      (xs.map (fun i => (a i : Rat) * x i)).sum -
        2 * (xs.map (fun i => (b i : Rat) * x i)).sum := by
    induction xs with
    | nil => simp; grind
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, Rat.intCast_sub, Rat.intCast_mul]
      grind
  exact aux (List.finRange n)

theorem negative_row_value {n : Nat} (a : Fin n → Int) (x : Point n) :
    dot (negativeRow a) x = -dot a x := by
  have he : dot (negativeRow a) x = dot a (fun i => -x i) := by
    unfold dot
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [negativeRow, Rat.intCast_neg]
    grind
  rw [he, dot_neg]

def adjacentConstraints {n : Nat} : List (Fin n → Int) → List (Inequality n)
  | [] => []
  | [_] => []
  | a :: b :: xs => ⟨differenceRow a b, 0⟩ :: adjacentConstraints (b :: xs)

def lastRow {n : Nat} : List (Fin n → Int) → Fin n → Int
  | [] => fun _ => 0
  | [a] => a
  | _ :: b :: xs => lastRow (b :: xs)

def geometricConstraints {n : Nat} (rows : List (Fin n → Int)) : List (Inequality n) :=
  (adjacentConstraints rows ++ [⟨lastRow rows, 1⟩, ⟨negativeRow (lastRow rows), -1⟩]) ++
    coordinateConstraints n

def rowValues {n : Nat} (x : Point n) (rows : List (Fin n → Int)) : List Rat :=
  rows.map (fun a => dot a x)

theorem last_row_value {n : Nat} (rows : List (Fin n → Int)) (hne : rows ≠ []) (x : Point n) :
    dot (lastRow rows) x = DKNV.lastValue (rowValues x rows) := by
  cases rows with
  | nil => exact False.elim (hne rfl)
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b bs => exact last_row_value (b :: bs) (by simp) x
termination_by rows.length

theorem adjacent_feasibility_iff {n : Nat} (rows : List (Fin n → Int)) (x : Point n) :
    Feasible (adjacentConstraints rows) x ↔ DKNV.GeometricChain (rowValues x rows) := by
  cases rows with
  | nil => simp [adjacentConstraints, Feasible, rowValues, DKNV.GeometricChain]
  | cons a xs =>
    cases xs with
    | nil => simp [adjacentConstraints, Feasible, rowValues, DKNV.GeometricChain]
    | cons b bs =>
      have ht := adjacent_feasibility_iff (b :: bs) x
      constructor
      · intro hf
        have hh := hf ⟨differenceRow a b, 0⟩ List.mem_cons_self
        change 0 ≤ dot (differenceRow a b) x at hh
        rw [difference_row_value] at hh
        refine ⟨by grind, ht.mp ?_⟩
        intro r hr
        exact hf r (List.mem_cons_of_mem _ hr)
      · rintro ⟨hh, hc⟩ r hr
        have htail := ht.mpr hc
        rcases List.mem_cons.mp hr with rfl | hr
        · change 0 ≤ dot (differenceRow a b) x
          rw [difference_row_value]
          grind
        · exact htail r hr
termination_by rows.length

theorem feasible_append_iff {n : Nat} (A B : List (Inequality n)) (x : Point n) :
    Feasible (A ++ B) x ↔ Feasible A x ∧ Feasible B x := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append_left B hr),
      fun r hr => h r (List.mem_append_right A hr)⟩
  · rintro ⟨ha, hb⟩ r hr
    exact (List.mem_append.mp hr).elim (ha r) (hb r)

/-- The concrete LP means exactly normalized geometric decay and nonnegative weights. -/
theorem geometric_feasibility_iff {n : Nat} (rows : List (Fin n → Int))
    (hne : rows ≠ []) (x : Point n) :
    Feasible (geometricConstraints rows) x ↔
      (∀ i, 0 ≤ x i) ∧ DKNV.GeometricChain (rowValues x rows) ∧
        DKNV.lastValue (rowValues x rows) = 1 := by
  rw [geometricConstraints, feasible_append_iff, feasible_append_iff,
    adjacent_feasibility_iff, coordinate_feasibility_iff]
  constructor
  · rintro ⟨⟨hc, hf⟩, hx⟩
    have h₁ := hf ⟨lastRow rows, 1⟩ (by simp)
    have h₂ := hf ⟨negativeRow (lastRow rows), -1⟩ (by simp)
    change 1 ≤ dot (lastRow rows) x at h₁
    change (-1 : Rat) ≤ dot (negativeRow (lastRow rows)) x at h₂
    rw [negative_row_value] at h₂
    rw [last_row_value rows hne x] at h₁ h₂
    exact ⟨hx, hc, by grind⟩
  · rintro ⟨hx, hc, he⟩
    refine ⟨⟨hc, ?_⟩, hx⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · change 1 ≤ dot (lastRow rows) x
      rw [last_row_value rows hne x, he]
      exact Rat.le_refl
    · have hr' : r = ⟨negativeRow (lastRow rows), -1⟩ := by simpa using hr
      subst r
      change (-1 : Rat) ≤ dot (negativeRow (lastRow rows)) x
      rw [negative_row_value, last_row_value rows hne x, he]
      exact Rat.le_refl

/-- Normalized geometric systems contain the explicit coordinate lower bounds. -/
theorem geometric_contains_coordinate_rows {n : Nat} (rows : List (Fin n → Int)) :
    ContainsCoordinateRows (geometricConstraints rows) :=
  contains_coordinate_rows_append _ _ (coordinate_constraints_contain_rows n)

/-- A normalized geometric system has a feasible point with full tight-row rank. -/
theorem normalized_geometric_full_rank_point {n : Nat} (rows : List (Fin n → Int))
    (hne : rows ≠ []) (x : Point n) (hx : ∀ i, 0 ≤ x i)
    (hc : DKNV.GeometricChain (rowValues x rows))
    (hl : DKNV.lastValue (rowValues x rows) = 1) :
    ∃ y : Point n, (∀ i, 0 ≤ y i) ∧ DKNV.GeometricChain (rowValues y rows) ∧
      DKNV.lastValue (rowValues y rows) = 1 ∧
      (∀ v : Point n, (∀ r ∈ geometricConstraints rows, Tight r y → value r v = 0) →
        v = (fun _ => 0)) := by
  have hfeas := (geometric_feasibility_iff rows hne x).mpr ⟨hx, hc, hl⟩
  obtain ⟨y, hy, hkernel⟩ := feasible_point_with_trivial_tight_kernel
    (geometricConstraints rows) (geometric_contains_coordinate_rows rows) ⟨x, hfeas⟩
  have hprops := (geometric_feasibility_iff rows hne y).mp hy
  exact ⟨y, hprops.1, hprops.2.1, hprops.2.2, hkernel⟩

theorem last_row_mem {n : Nat} (rows : List (Fin n → Int)) (hne : rows ≠ []) :
    lastRow rows ∈ rows := by
  cases rows with
  | nil => exact False.elim (hne rfl)
  | cons a xs =>
    cases xs with
    | nil => simp [lastRow]
    | cons b bs =>
      have ht := last_row_mem (b :: bs) (by simp)
      exact List.mem_cons_of_mem a ht
termination_by rows.length

theorem adjacent_constraint_bounds {n : Nat} (rows : List (Fin n → Int))
    (hrows : ∀ a ∈ rows, ∀ i, (a i).natAbs ≤ 1) :
    ∀ r ∈ adjacentConstraints rows, r.rhs.natAbs ≤ 1 ∧
      ∀ i, (r.coefficient i).natAbs ≤ 3 := by
  cases rows with
  | nil => simp [adjacentConstraints]
  | cons a xs =>
    cases xs with
    | nil => simp [adjacentConstraints]
    | cons b bs =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨by change (0 : Int).natAbs ≤ 1; decide, ?_⟩
        intro i
        have ha := hrows a (by simp) i
        have hb := hrows b (by simp) i
        change (a i - 2 * b i).natAbs ≤ 3
        omega
      · exact adjacent_constraint_bounds (b :: bs)
          (fun a ha => hrows a (List.mem_cons_of_mem _ ha)) r hr
termination_by rows.length

/-- Every integer LP coefficient has magnitude at most three; every RHS at most one. -/
theorem geometric_constraint_bounds {n : Nat} (rows : List (Fin n → Int))
    (hne : rows ≠ []) (hrows : ∀ a ∈ rows, ∀ i, (a i).natAbs ≤ 1) :
    ∀ r ∈ geometricConstraints rows, r.rhs.natAbs ≤ 1 ∧
      ∀ i, (r.coefficient i).natAbs ≤ 3 := by
  intro r hr
  have hlast := hrows (lastRow rows) (last_row_mem rows hne)
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact adjacent_constraint_bounds rows hrows r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨by change (1 : Int).natAbs ≤ 1; decide, fun i => Nat.le_trans (hlast i) (by decide)⟩
      · have he : r = ⟨negativeRow (lastRow rows), -1⟩ := by simpa using hr
        subst r
        refine ⟨by change (-1 : Int).natAbs ≤ 1; decide, ?_⟩
        intro i
        change (-(lastRow rows i)).natAbs ≤ 3
        rw [Int.natAbs_neg]
        exact Nat.le_trans (hlast i) (by decide)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    refine ⟨by change (0 : Int).natAbs ≤ 1; decide, ?_⟩
    intro j
    change (coordinateRow i j).natAbs ≤ 3
    by_cases he : j = i <;> simp [coordinateRow, he]

end RationalFace
end Paper2
