import Paper2.FiniteSelections

/-!
Finite rational polyhedral face movement, using actual constraint slacks.
This supplies the constructive step in bounded-feasible-point existence;
no extreme-point or determinant theorem is assumed here.
-/
namespace Paper2
namespace RationalFace

abbrev Point (n : Nat) := Fin n → Rat

structure Inequality (n : Nat) where
  coefficient : Fin n → Int
  rhs : Int

def dot {n : Nat} (a : Fin n → Int) (x : Point n) : Rat :=
  ((List.finRange n).map (fun i => (a i : Rat) * x i)).sum

def value {n : Nat} (r : Inequality n) (x : Point n) : Rat := dot r.coefficient x

def Feasible {n : Nat} (C : List (Inequality n)) (x : Point n) : Prop :=
  ∀ r ∈ C, (r.rhs : Rat) ≤ value r x

abbrev Tight {n : Nat} (r : Inequality n) (x : Point n) : Prop := value r x = r.rhs

def move {n : Nat} (x v : Point n) (t : Rat) : Point n := fun i => x i + t * v i

def slackRatio {n : Nat} (r : Inequality n) (x v : Point n) : Rat :=
  (value r x - (r.rhs : Rat)) / (-value r v)

theorem dot_move {n : Nat} (a : Fin n → Int) (x v : Point n) (t : Rat) :
    dot a (move x v t) = dot a x + t * dot a v := by
  have aux (xs : List (Fin n)) :
      (xs.map (fun i => (a i : Rat) * (x i + t * v i))).sum =
      (xs.map (fun i => (a i : Rat) * x i)).sum +
        t * (xs.map (fun i => (a i : Rat) * v i)).sum := by
    induction xs with
    | nil => simp; grind
    | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  exact aux (List.finRange n)

theorem value_move {n : Nat} (r : Inequality n) (x v : Point n) (t : Rat) :
    value r (move x v t) = value r x + t * value r v := dot_move r.coefficient x v t

private theorem finite_minimum_rat {α : Type} (f : α → Rat) (xs : List α)
    (hne : xs ≠ []) : ∃ x ∈ xs, ∀ y ∈ xs, f x ≤ f y := by
  cases hr : finiteArgmax (fun x => -f x) xs with
  | none => exact False.elim (hne ((finiteArgmax_none_iff _ xs).mp hr))
  | some x =>
    refine ⟨x, finiteArgmax_mem _ xs x hr, ?_⟩
    intro y hy
    have h := finiteArgmax_dominates (fun x => -f x) xs x hr y hy
    grind

/--
A direction annihilating all tight constraints can move a positive distance
until another constraint becomes tight. Every formerly tight row stays tight.
-/
theorem move_to_new_tight_constraint {n : Nat} (C : List (Inequality n))
    (x v : Point n) (hx : Feasible C x)
    (hzero : ∀ r ∈ C, Tight r x → value r v = 0)
    (hnegative : ∃ r ∈ C, value r v < 0) :
    ∃ t r, 0 < t ∧ r ∈ C ∧ value r v < 0 ∧ ¬ Tight r x ∧
      Feasible C (move x v t) ∧ Tight r (move x v t) ∧
      (∀ q ∈ C, Tight q x → Tight q (move x v t)) := by
  let negatives := C.filter (fun r => decide (value r v < 0))
  have hm (r : Inequality n) : r ∈ negatives ↔ r ∈ C ∧ value r v < 0 := by
    simp [negatives]
  have hn : negatives ≠ [] := by
    obtain ⟨r, hr, hv⟩ := hnegative
    intro he
    have hmem := (hm r).mpr ⟨hr, hv⟩
    simp [he] at hmem
  obtain ⟨r, hr, hbest⟩ := finite_minimum_rat (fun q => slackRatio q x v) negatives hn
  have hrC := ((hm r).mp hr).1
  have hrneg := ((hm r).mp hr).2
  have hrstrict : (r.rhs : Rat) < value r x := by
    have hle := hx r hrC
    have hne : value r x ≠ (r.rhs : Rat) := by
      intro he
      have hz := hzero r hrC he
      grind
    grind
  have hratioid : slackRatio r x v * (-value r v) = value r x - (r.rhs : Rat) :=
    Rat.div_mul_cancel (by grind)
  have hstep : 0 < slackRatio r x v := by
    apply Rat.lt_of_mul_lt_mul_right (c := -value r v)
    · grind
    · grind
  refine ⟨slackRatio r x v, r, hstep, hrC, hrneg, ?_, ?_, ?_, ?_⟩
  · unfold Tight
    grind
  · intro q hq
    rw [value_move]
    have hqfeas := hx q hq
    by_cases hqneg : value q v < 0
    · have hmin := hbest q ((hm q).mpr ⟨hq, hqneg⟩)
      have hqid : slackRatio q x v * (-value q v) = value q x - (q.rhs : Rat) :=
        Rat.div_mul_cancel (by grind)
      have hmul := Rat.mul_le_mul_of_nonneg_right hmin (show 0 ≤ -value q v by grind)
      grind
    · have hmul := Rat.mul_nonneg (Rat.le_of_lt hstep) (show 0 ≤ value q v by grind)
      grind
  · unfold Tight
    rw [value_move]
    grind
  · intro q hq hqt
    unfold Tight at *
    rw [value_move, hzero q hq hqt]
    simp [hqt]
    grind

def tightCount {n : Nat} (C : List (Inequality n)) (x : Point n) : Nat :=
  (C.filter (fun r => decide (Tight r x))).length

private theorem filter_count_mono {α : Type} (xs : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
    have hh := hpq x List.mem_cons_self
    cases hx : p x <;> cases hq : q x <;> simp_all <;> omega

private theorem filter_count_strict {α : Type} (xs : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ xs, p x = true → q x = true)
    (x : α) (hx : x ∈ xs) (hp : p x = false) (hq : q x = true) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have htail : ∀ z ∈ ys, p z = true → q z = true :=
      fun z hz => hpq z (List.mem_cons_of_mem y hz)
    rcases List.mem_cons.mp hx with he | ht
    · subst y
      have hm := filter_count_mono ys p q htail
      simp [hp, hq]
      omega
    · have hi := ih htail ht
      have hh := hpq y List.mem_cons_self
      cases hy : p y <;> cases hqy : q y <;> simp_all <;> omega

theorem new_tight_constraint_increases_count {n : Nat} (C : List (Inequality n))
    (x y : Point n) (r : Inequality n) (hr : r ∈ C) (hnot : ¬ Tight r x)
    (hyes : Tight r y) (hpreserve : ∀ q ∈ C, Tight q x → Tight q y) :
    tightCount C x < tightCount C y := by
  unfold tightCount
  refine filter_count_strict C _ _ ?_ r hr ?_ ?_
  · intro q hq ht
    simp only [decide_eq_true_eq] at *
    exact hpreserve q hq ht
  · simp [hnot]
  · exact decide_eq_true hyes

/-- Maximal active-face codimension is available using only a finite count choice. -/
theorem maximal_tight_feasible_point {n : Nat} (C : List (Inequality n))
    (hfeas : ∃ x, Feasible C x) :
    ∃ x, Feasible C x ∧ ∀ y, Feasible C y → tightCount C y ≤ tightCount C x := by
  classical
  let ks := (List.range (C.length + 1)).filter
    (fun k => decide (∃ x : Point n, Feasible C x ∧ tightCount C x = k))
  have hm (k : Nat) : k ∈ ks ↔
      k < C.length + 1 ∧ ∃ x : Point n, Feasible C x ∧ tightCount C x = k := by
    simp [ks]
  have hxmem (x : Point n) (hx : Feasible C x) : tightCount C x ∈ ks := by
    apply (hm _).mpr
    refine ⟨?_, x, hx, rfl⟩
    have hb := List.length_filter_le (fun r => decide (Tight r x)) C
    unfold tightCount
    omega
  have hne : ks ≠ [] := by
    obtain ⟨x, hx⟩ := hfeas
    have hh := hxmem x hx
    intro he
    simp [he] at hh
  cases hk : finiteArgmax (fun k : Nat => (k : Rat)) ks with
  | none => exact False.elim (hne ((finiteArgmax_none_iff _ ks).mp hk))
  | some k =>
    obtain ⟨x, hx, hcount⟩ := ((hm k).mp (finiteArgmax_mem _ ks k hk)).2
    refine ⟨x, hx, ?_⟩
    intro y hy
    have hh := finiteArgmax_dominates (fun k : Nat => (k : Rat)) ks k hk (tightCount C y)
      (hxmem y hy)
    rw [hcount]
    exact Rat.natCast_le_natCast.mp hh

theorem dot_neg {n : Nat} (a : Fin n → Int) (v : Point n) :
    dot a (fun i => -v i) = -dot a v := by
  have aux (xs : List (Fin n)) :
      (xs.map (fun i => (a i : Rat) * (-v i))).sum =
      -(xs.map (fun i => (a i : Rat) * v i)).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  exact aux (List.finRange n)

theorem value_neg {n : Nat} (r : Inequality n) (v : Point n) :
    value r (fun i => -v i) = -value r v := dot_neg r.coefficient v

/-- Coordinate lower-bound rows prohibit an affine line in the feasible set. -/
def ContainsCoordinateRows {n : Nat} (C : List (Inequality n)) : Prop :=
  ∀ i : Fin n, ∃ r ∈ C, ∀ v : Point n, value r v = v i

/--
A nonempty rational feasible family containing coordinate rows has a feasible
point whose tight rows have trivial joint kernel. This is the full-rank vertex
existence ingredient, proved through finite slack steps and maximal tight count.
-/
theorem feasible_point_with_trivial_tight_kernel {n : Nat} (C : List (Inequality n))
    (hcoords : ContainsCoordinateRows C) (hfeas : ∃ x, Feasible C x) :
    ∃ x, Feasible C x ∧ ∀ v : Point n,
      (∀ r ∈ C, Tight r x → value r v = 0) → v = (fun _ => 0) := by
  classical
  obtain ⟨x, hx, hmax⟩ := maximal_tight_feasible_point C hfeas
  refine ⟨x, hx, ?_⟩
  intro v hv
  have hnoNegative (w : Point n) (hw : ∀ r ∈ C, Tight r x → value r w = 0) :
      ¬ ∃ r ∈ C, value r w < 0 := by
    intro hn
    obtain ⟨t, r, _, hr, _, hnot, hnew, htight, hpreserve⟩ :=
      move_to_new_tight_constraint C x w hx hw hn
    have hlt := new_tight_constraint_increases_count C x (move x w t) r hr hnot htight hpreserve
    have hle := hmax (move x w t) hnew
    omega
  funext i
  obtain ⟨r, hr, hrow⟩ := hcoords i
  have hnonneg : 0 ≤ v i := by
    apply Classical.byContradiction
    intro hh
    have hn : value r v < 0 := by rw [hrow]; grind
    exact hnoNegative v hv ⟨r, hr, hn⟩
  have hnonpos : v i ≤ 0 := by
    apply Classical.byContradiction
    intro hh
    have hnegKernel : ∀ q ∈ C, Tight q x → value q (fun j => -v j) = 0 := by
      intro q hq ht
      rw [value_neg, hv q hq ht]
      simp
    have hn : value r (fun j => -v j) < 0 := by rw [hrow]; grind
    exact hnoNegative (fun j => -v j) hnegKernel ⟨r, hr, hn⟩
  grind

def coordinateRow {n : Nat} (i : Fin n) : Fin n → Int := fun j => if j = i then 1 else 0

def coordinateInequality {n : Nat} (i : Fin n) : Inequality n := ⟨coordinateRow i, 0⟩

def coordinateConstraints (n : Nat) : List (Inequality n) :=
  (List.finRange n).map coordinateInequality

private theorem sum_indicator_rat {α : Type} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) (i : α) (r : Rat) :
    (xs.map (fun j => if j = i then r else 0)).sum = (if i ∈ xs then r else 0) := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    have hparts := List.nodup_cons.mp hnd
    have ht := ih hparts.2
    by_cases he : j = i
    · subst j
      simp [ht, hparts.1]
      grind
    · by_cases hm : i ∈ xs
      · simp [he, hm, ht]
        grind
      · have hi : i ≠ j := Ne.symm he
        simp [he, hi, hm, ht]
        grind

theorem coordinate_row_value {n : Nat} (i : Fin n) (v : Point n) :
    dot (coordinateRow i) v = v i := by
  have hm : (fun j => ((coordinateRow i j : Int) : Rat) * v j) =
      (fun j => if j = i then v i else 0) := by
    funext j
    by_cases he : j = i
    · subst j
      simp [coordinateRow]
    · simp [coordinateRow, he]
  unfold dot
  rw [hm, sum_indicator_rat _ (List.nodup_finRange n)]
  simp

theorem coordinate_constraints_contain_rows (n : Nat) :
    ContainsCoordinateRows (coordinateConstraints n) := by
  intro i
  refine ⟨coordinateInequality i, ?_, ?_⟩
  · simp [coordinateConstraints]
  · intro v
    exact coordinate_row_value i v

theorem coordinate_feasibility_iff {n : Nat} (x : Point n) :
    Feasible (coordinateConstraints n) x ↔ ∀ i, 0 ≤ x i := by
  constructor
  · intro hx i
    have hh := hx (coordinateInequality i) (by simp [coordinateConstraints])
    change 0 ≤ dot (coordinateRow i) x at hh
    simpa only [coordinate_row_value] using hh
  · intro hx r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    change 0 ≤ dot (coordinateRow i) x
    rw [coordinate_row_value]
    exact hx i

theorem contains_coordinate_rows_append {n : Nat} (A B : List (Inequality n))
    (hB : ContainsCoordinateRows B) : ContainsCoordinateRows (A ++ B) := by
  intro i
  obtain ⟨r, hr, he⟩ := hB i
  exact ⟨r, List.mem_append_right A hr, he⟩

end RationalFace
end Paper2
