import Paper2.RationalPolyhedralFace

/-! Finite rational row-basis extraction by explicit elimination.
No rank/determinant library or nonsingular-subsystem axiom is imported. -/
namespace Paper2
namespace RationalBasis

abbrev Row (n : Nat) := Fin n → Rat

def dot {n : Nat} (a x : Row n) : Rat :=
  ((List.finRange n).map (fun i => a i * x i)).sum

def tail {n : Nat} (a : Row (n + 1)) : Row n := fun i => a i.succ

def Eliminated {n : Nat} (p a : Row (n + 1)) : Row n :=
  fun i => a i.succ - (a 0 / p 0) * p i.succ

def lift {n : Nat} (p : Row (n + 1)) (v : Row n) : Row (n + 1) :=
  Fin.cases (-dot (tail p) v / p 0) v

def JointKernelTrivial {α : Type} {n : Nat} (rows : α → Row n) (xs : List α) : Prop :=
  ∀ v : Row n, (∀ a ∈ xs, dot (rows a) v = 0) → v = (fun _ => 0)

theorem dot_succ {n : Nat} (a x : Row (n + 1)) :
    dot a x = a 0 * x 0 + dot (tail a) (tail x) := by
  simp only [dot, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def]
  rfl

theorem dot_zero {n : Nat} (a : Row n) : dot a (fun _ => 0) = 0 := by
  have aux (xs : List (Fin n)) : (xs.map (fun i => a i * 0)).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  exact aux (List.finRange n)

theorem dot_eliminated {n : Nat} (p a : Row (n + 1)) (v : Row n) :
    dot (Eliminated p a) v = dot (tail a) v - (a 0 / p 0) * dot (tail p) v := by
  have aux (xs : List (Fin n)) :
      (xs.map (fun i => (a i.succ - (a 0 / p 0) * p i.succ) * v i)).sum =
      (xs.map (fun i => a i.succ * v i)).sum -
        (a 0 / p 0) * (xs.map (fun i => p i.succ * v i)).sum := by
    induction xs with
    | nil => simp; grind
    | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  exact aux (List.finRange n)

theorem mul_right_cancel_rat (a b c : Rat) (hc : c ≠ 0) (he : a * c = b * c) : a = b := by
  have hz : (a - b) * c = 0 := by grind
  rcases Rat.mul_eq_zero.mp hz with heq | heq
  · grind
  · exact False.elim (hc heq)

theorem dot_pivot_lift {n : Nat} (p : Row (n + 1)) (v : Row n) (hp : p 0 ≠ 0) :
    dot p (lift p v) = 0 := by
  rw [dot_succ]
  have hd : (-dot (tail p) v / p 0) * p 0 = -dot (tail p) v := Rat.div_mul_cancel hp
  change p 0 * (-dot (tail p) v / p 0) + dot (tail p) v = 0
  grind

theorem dot_lift_eq_eliminated {n : Nat} (p a : Row (n + 1)) (v : Row n)
    (hp : p 0 ≠ 0) : dot a (lift p v) = dot (Eliminated p a) v := by
  rw [dot_succ, dot_eliminated]
  change a 0 * (-dot (tail p) v / p 0) + dot (tail a) v =
    dot (tail a) v - (a 0 / p 0) * dot (tail p) v
  have h₁ : (-dot (tail p) v / p 0) * p 0 = -dot (tail p) v := Rat.div_mul_cancel hp
  have h₂ : (a 0 / p 0) * p 0 = a 0 := Rat.div_mul_cancel hp
  apply mul_right_cancel_rat _ _ (p 0) hp
  grind

/-- Full joint rank supplies a row whose first entry is nonzero. -/
theorem exists_pivot {α : Type} {n : Nat} (rows : α → Row (n + 1)) (xs : List α)
    (hkernel : JointKernelTrivial rows xs) : ∃ p ∈ xs, rows p 0 ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro hn
  have hz : ∀ a ∈ xs, rows a 0 = 0 := by
    intro a ha
    apply Classical.byContradiction
    intro he
    exact hn ⟨a, ha, he⟩
  let e : Row (n + 1) := Fin.cases 1 (fun _ => 0)
  have he : e = (fun _ => 0) := by
    apply hkernel
    intro a ha
    rw [dot_succ]
    change rows a 0 * 1 + dot (tail (rows a)) (fun _ => 0) = 0
    rw [hz a ha, dot_zero]
    grind
  have hzero := congrFun he 0
  change (1 : Rat) = 0 at hzero
  contradiction

/-- Elimination preserves triviality of the remaining joint kernel. -/
theorem eliminated_kernel_trivial {α : Type} {n : Nat} (rows : α → Row (n + 1))
    (xs : List α) (p : α) (hp : rows p 0 ≠ 0)
    (hkernel : JointKernelTrivial rows xs) :
    JointKernelTrivial (fun a => Eliminated (rows p) (rows a)) xs := by
  intro v hv
  have hl : lift (rows p) v = (fun _ => 0) := by
    apply hkernel
    intro a ha
    rw [dot_lift_eq_eliminated _ _ _ hp]
    exact hv a ha
  funext i
  exact congrFun hl i.succ

/-- Lift a basis of the eliminated rows back to a full-rank subsystem. -/
theorem prepend_pivot_kernel_trivial {α : Type} {n : Nat} (rows : α → Row (n + 1))
    (p : α) (xs : List α) (hp : rows p 0 ≠ 0)
    (hkernel : JointKernelTrivial (fun a => Eliminated (rows p) (rows a)) xs) :
    JointKernelTrivial rows (p :: xs) := by
  intro v hv
  have hpv := hv p List.mem_cons_self
  have hvTail : tail v = (fun _ => 0) := by
    apply hkernel
    intro a ha
    have hav := hv a (List.mem_cons_of_mem p ha)
    rw [dot_succ] at hpv hav
    rw [dot_eliminated]
    have hd : (rows a 0 / rows p 0) * rows p 0 = rows a 0 := Rat.div_mul_cancel hp
    apply mul_right_cancel_rat _ _ (rows p 0) hp
    grind
  have hv0 : v 0 = 0 := by
    rw [dot_succ, hvTail, dot_zero] at hpv
    have hz : rows p 0 * v 0 = 0 := by grind
    rcases Rat.mul_eq_zero.mp hz with h | h
    · exact False.elim (hp h)
    · exact h
  funext i
  refine Fin.cases hv0 (fun j => ?_) i
  exact congrFun hvTail j

/-- Exactly n input rows suffice whenever the finite input family has trivial joint kernel. -/
theorem full_rank_subsystem_exists {α : Type} {n : Nat} (rows : α → Row n) (xs : List α)
    (hkernel : JointKernelTrivial rows xs) :
    ∃ selected : List α, selected.length = n ∧ (∀ a ∈ selected, a ∈ xs) ∧
      JointKernelTrivial rows selected := by
  induction n with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    intro v _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨p, hpx, hp⟩ := exists_pivot rows xs hkernel
    have hred := eliminated_kernel_trivial rows xs p hp hkernel
    obtain ⟨bs, hlen, hmem, hb⟩ := ih (fun a => Eliminated (rows p) (rows a)) hred
    refine ⟨p :: bs, by simp [hlen], ?_, prepend_pivot_kernel_trivial rows p bs hp hb⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hpx
    · exact hmem a ha

end RationalBasis
end Paper2
