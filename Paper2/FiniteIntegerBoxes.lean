import Std

/-! Exact finite-box counting and pigeonhole tools for bounded rational solutions. -/
namespace Paper2
namespace IntegerBoxes

def natBox : (n K : Nat) → List (Fin n → Nat)
  | 0, _ => [fun i => Fin.elim0 i]
  | n + 1, K => (List.range (K + 1)).flatMap
      (fun a => (natBox n K).map (fun v => Fin.cases a v))

theorem nat_box_length (n K : Nat) : (natBox n K).length = (K + 1) ^ n := by
  induction n with
  | zero => simp [natBox]
  | succ n ih =>
    have aux (xs : List Nat) :
        (xs.flatMap (fun a => (natBox n K).map (fun v => (Fin.cases a v : Fin (n + 1) → Nat)))).length =
          xs.length * (natBox n K).length := by
      induction xs with
      | nil => simp
      | cons a xs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
    rw [natBox, aux, List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

theorem nat_box_nodup (n K : Nat) : (natBox n K).Nodup := by
  induction n with
  | zero => simp [natBox]
  | succ n ih =>
    unfold natBox
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      apply ih.imp
      intro v w hvw heq
      apply hvw
      funext i
      exact congrFun heq i.succ
    · apply (List.nodup_range : (List.range (K + 1)).Nodup).imp
      intro a b hab u hu v hv heq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
      exact hab (congrFun heq 0)

theorem mem_nat_box {n K : Nat} (v : Fin n → Nat) :
    v ∈ natBox n K ↔ ∀ i, v i ≤ K := by
  induction n with
  | zero =>
    have he : v = fun i : Fin 0 => Fin.elim0 i := by funext i; exact Fin.elim0 i
    simp [natBox, he]
  | succ n ih =>
    constructor
    · intro hv
      obtain ⟨a, ha, hv'⟩ := List.mem_flatMap.mp hv
      obtain ⟨w, hw, heq⟩ := List.mem_map.mp hv'
      subst v
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change a ≤ K
        have hh := List.mem_range.mp ha
        omega
      · exact (ih w).mp hw j
    · intro hv
      apply List.mem_flatMap.mpr
      refine ⟨v 0, List.mem_range.mpr (by have := hv 0; omega), ?_⟩
      apply List.mem_map.mpr
      refine ⟨fun i => v i.succ, (ih _).mpr (fun i => hv i.succ), ?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

def intBox (n R : Nat) : List (Fin n → Int) :=
  (natBox n (2 * R)).map (fun v i => (v i : Int) - (R : Int))

theorem int_box_length (n R : Nat) : (intBox n R).length = (2 * R + 1) ^ n := by
  simp [intBox, nat_box_length]

theorem mem_int_box_of_bounds {n R : Nat} (v : Fin n → Int)
    (hv : ∀ i, -(R : Int) ≤ v i ∧ v i ≤ (R : Int)) : v ∈ intBox n R := by
  let w : Fin n → Nat := fun i => (v i + (R : Int)).toNat
  apply List.mem_map.mpr
  refine ⟨w, (mem_nat_box w).mpr ?_, ?_⟩
  · intro i
    have h := hv i
    dsimp [w]
    omega
  · funext i
    have h := hv i
    dsimp [w]
    omega

/-- A map from more distinct input records than possible output records has a collision. -/
theorem finite_pigeonhole {α β : Type} (xs : List α) (ys : List β) (f : α → β)
    (hxs : xs.Nodup) (hmap : ∀ x ∈ xs, f x ∈ ys) (hlen : ys.length < xs.length) :
    ∃ u ∈ xs, ∃ v ∈ xs, u ≠ v ∧ f u = f v := by
  classical
  apply Classical.byContradiction
  intro hn
  have hnd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply hxs.imp_of_mem
    intro u v hu hv hne heq
    exact hn ⟨u, hu, v, hv, hne, heq⟩
  have hlen' := hnd.length_le_of_subset (by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hmap a ha)
  simp only [List.length_map] at hlen'
  omega

end IntegerBoxes
end Paper2
