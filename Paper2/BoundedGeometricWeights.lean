import Paper2.FullRankTightSubsystem
import Paper2.IntegerImageCollision
import Paper2.IntegerDependenceBound

/-! Complete bounded normalized feasible-vector existence, using rational face
movement, finite row-basis extraction, and integer-box pigeonhole counting.
No determinant, Cramer, extreme-point, or geometric-length axiom is assumed. -/
namespace Paper2
namespace RationalFace

theorem normalized_geometric_bounded_point {n : Nat} (rows : List (Fin n → Int))
    (hne : rows ≠ []) (hrows : ∀ a ∈ rows, ∀ i, (a i).natAbs ≤ 1)
    (x : Point n) (hx : ∀ i, 0 ≤ x i) (hc : DKNV.GeometricChain (rowValues x rows))
    (hl : DKNV.lastValue (rowValues x rows) = 1) :
    ∃ y : Point n, (∀ i, 0 ≤ y i ∧ y i ≤ (IntegerCollision.dependenceBound n : Rat)) ∧
      DKNV.GeometricChain (rowValues y rows) ∧ DKNV.lastValue (rowValues y rows) = 1 := by
  obtain ⟨y, system, hy, hcy, hly, hs, hk⟩ := geometric_square_system_exists rows hne hrows x hx hc hl
  let A : Fin n → Fin n → Int := fun j => (system j).coefficient
  let b : Fin n → Int := fun j => (system j).rhs
  obtain ⟨d, t, hneDep, hd, hdep⟩ := IntegerCollision.short_augmented_dependence A b
    (fun j => (hs j).2.2) (fun j => (hs j).2.1)
  have hsolution : ∀ j, RationalBasis.dot (fun i => (A j i : Rat)) y = (b j : Rat) :=
    fun j => (hs j).1
  have hbound := IntegerDependence.bounded_solution_of_integer_dependence A b y hk hsolution hy
    d t (IntegerCollision.dependenceBound n) hneDep hd hdep
  exact ⟨y, fun i => ⟨hy i, hbound.2 i⟩, hcy, hly⟩

end RationalFace
namespace DKNV

/-- Total list indexing with a zero default, used only under exact length proofs. -/
def intListFunction (n : Nat) (xs : List Int) : Fin n → Int := fun i => xs[i.val]?.getD 0

def ratListFunction (n : Nat) (xs : List Rat) : Fin n → Rat := fun i => xs[i.val]?.getD 0

theorem ofFn_int_list_function {n : Nat} (xs : List Int) (hlen : xs.length = n) :
    List.ofFn (intListFunction n xs) = xs := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi hj
  simp only [List.getElem_ofFn, intListFunction]
  rw [List.getElem?_eq_getElem hj]
  rfl

theorem ofFn_rat_list_function {n : Nat} (xs : List Rat) (hlen : xs.length = n) :
    List.ofFn (ratListFunction n xs) = xs := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi hj
  simp only [List.getElem_ofFn, ratListFunction]
  rw [List.getElem?_eq_getElem hj]
  rfl

theorem ternary_dot_ofFn {n : Nat} (w : Fin n → Rat) (a : Fin n → Int) :
    ternaryDot (List.ofFn w) (List.ofFn a) = RationalFace.dot a w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, ternaryDot, ih]
    unfold RationalFace.dot
    rw [List.finRange_succ]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [Rat.mul_comm]

theorem dot_list_functions {n : Nat} (ws : List Rat) (row : List Int)
    (hw : ws.length = n) (hr : row.length = n) :
    RationalFace.dot (intListFunction n row) (ratListFunction n ws) = ternaryDot ws row := by
  rw [← ternary_dot_ofFn, ofFn_int_list_function row hr, ofFn_rat_list_function ws hw]

theorem list_function_value_mem {n : Nat} (row : List Int) (hlen : row.length = n) (i : Fin n) :
    intListFunction n row i ∈ row := by
  have hi : i.val < row.length := by omega
  simp only [intListFunction, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem rat_list_function_value_mem {n : Nat} (ws : List Rat) (hlen : ws.length = n) (i : Fin n) :
    ratListFunction n ws i ∈ ws := by
  have hi : i.val < ws.length := by omega
  simp only [ratListFunction, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem row_values_list_functions {n : Nat} (ws : List Rat) (rows : List (List Int))
    (hw : ws.length = n) (hr : ∀ row ∈ rows, row.length = n) :
    RationalFace.rowValues (ratListFunction n ws) (rows.map (intListFunction n)) = dotValues ws rows := by
  simp only [RationalFace.rowValues, dotValues, List.map_map]
  apply List.map_congr_left
  intro row hrow
  exact dot_list_functions ws row hw (hr row hrow)

theorem row_values_to_list {n : Nat} (y : Fin n → Rat) (rows : List (List Int))
    (hr : ∀ row ∈ rows, row.length = n) :
    RationalFace.rowValues y (rows.map (intListFunction n)) = dotValues (List.ofFn y) rows := by
  simp only [RationalFace.rowValues, dotValues, List.map_map]
  apply List.map_congr_left
  intro row hrow
  change RationalFace.dot (intListFunction n row) y = ternaryDot (List.ofFn y) row
  rw [← ternary_dot_ofFn, ofFn_int_list_function row (hr row hrow)]

/-- Complete small-weight replacement for a normalized finite ternary-sum system. -/
theorem bounded_normalized_weights_exist {n : Nat} (ws : List Rat) (rows : List (List Int))
    (hrows : rows ≠ []) (hwlen : ws.length = n) (hw : ∀ w ∈ ws, 0 ≤ w)
    (hrlen : ∀ row ∈ rows, row.length = n)
    (hrternary : ∀ row ∈ rows, ∀ z ∈ row, z.natAbs ≤ 1)
    (hchain : GeometricChain (dotValues ws rows)) (hlast : lastValue (dotValues ws rows) = 1) :
    ∃ ws' : List Rat, ws'.length = n ∧
      (∀ w ∈ ws', 0 ≤ w ∧ w ≤ (IntegerCollision.dependenceBound n : Rat)) ∧
      GeometricChain (dotValues ws' rows) ∧ lastValue (dotValues ws' rows) = 1 := by
  let rs := rows.map (intListFunction n)
  have hrs : rs ≠ [] := by simpa [rs] using hrows
  have hb : ∀ a ∈ rs, ∀ i, (a i).natAbs ≤ 1 := by
    intro a ha i
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp ha
    exact hrternary row hrow _ (list_function_value_mem row (hrlen row hrow) i)
  have he := row_values_list_functions ws rows hwlen hrlen
  obtain ⟨y, hy, hc, hl⟩ := RationalFace.normalized_geometric_bounded_point rs hrs hb
    (ratListFunction n ws) (fun i => hw _ (rat_list_function_value_mem ws hwlen i))
    (by rw [he]; exact hchain) (by rw [he]; exact hlast)
  refine ⟨List.ofFn y, by simp, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hy i
  · rw [row_values_to_list y rows hrlen] at hc
    exact hc
  · rw [row_values_to_list y rows hrlen] at hl
    exact hl

end DKNV
end Paper2
