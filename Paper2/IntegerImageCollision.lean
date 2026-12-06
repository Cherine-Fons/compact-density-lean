import Paper2.FiniteIntegerBoxes

/-!
A short nonzero integer dependence in an n by (n+1) bounded integer matrix,
proved by exact finite-box pigeonhole counting. This replaces determinant and
Cramer infrastructure in the geometric-sum length argument.
-/
namespace Paper2
namespace IntegerCollision

def integerDot {n : Nat} (a z : Fin n → Int) : Int :=
  ((List.finRange n).map (fun i => a i * z i)).sum

def augmentedImage {n : Nat} (A : Fin n → Fin n → Int) (b : Fin n → Int)
    (z : Fin (n + 1) → Nat) : Fin n → Int :=
  fun j => integerDot (A j) (fun i => (z i.succ : Int)) + b j * (z 0 : Int)

def dependenceBound (n : Nat) : Nat := (6 * n + 3) ^ n

theorem integer_dot_natAbs_le {n : Nat} (a z : Fin n → Int) (B K : Nat)
    (ha : ∀ i, (a i).natAbs ≤ B) (hz : ∀ i, (z i).natAbs ≤ K) :
    (integerDot a z).natAbs ≤ n * (B * K) := by
  have aux (xs : List (Fin n)) :
      ((xs.map (fun i => a i * z i)).sum).natAbs ≤ xs.length * (B * K) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have hm : (a i * z i).natAbs ≤ B * K := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ha i) (hz i)
      have hs := Int.natAbs_add_le (a i * z i) ((xs.map (fun i => a i * z i)).sum)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hsum := Nat.le_trans hs (Nat.add_le_add hm ih)
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (B * K)] using hsum
  simpa only [integerDot, List.length_finRange] using aux (List.finRange n)

theorem augmented_image_bound {n K : Nat} (A : Fin n → Fin n → Int) (b : Fin n → Int)
    (hA : ∀ j i, (A j i).natAbs ≤ 3) (hb : ∀ j, (b j).natAbs ≤ 1)
    (z : Fin (n + 1) → Nat) (hz : ∀ i, z i ≤ K) :
    ∀ j, (augmentedImage A b z j).natAbs ≤ (3 * n + 1) * K := by
  intro j
  have hdot := integer_dot_natAbs_le (A j) (fun i => (z i.succ : Int)) 3 K (hA j)
    (fun i => by simpa using hz i.succ)
  have hlast : (b j * (z 0 : Int)).natAbs ≤ K := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hm := Nat.mul_le_mul (hb j) (hz 0)
    simpa using hm
  have hs := Int.natAbs_add_le (integerDot (A j) (fun i => (z i.succ : Int))) (b j * (z 0 : Int))
  have htotal := Nat.le_trans hs (Nat.add_le_add hdot hlast)
  change (augmentedImage A b z j).natAbs ≤ _ at htotal
  have he : n * (3 * K) + K = (3 * n + 1) * K := by grind
  rw [he] at htotal
  exact htotal

/-- The input integer box has strictly more points than the entire bounded image box. -/
theorem augmented_box_cardinality (n : Nat) :
    (2 * ((3 * n + 1) * dependenceBound n) + 1) ^ n <
      (dependenceBound n + 1) ^ (n + 1) := by
  have hK : 0 < dependenceBound n := Nat.pow_pos (by omega)
  have hbase : 2 * ((3 * n + 1) * dependenceBound n) + 1 ≤
      (6 * n + 3) * dependenceBound n := by
    have he : (6 * n + 3) * dependenceBound n =
      2 * ((3 * n + 1) * dependenceBound n) + dependenceBound n := by grind
    rw [he]
    omega
  have hp := Nat.pow_le_pow_left hbase n
  have he : ((6 * n + 3) * dependenceBound n) ^ n = dependenceBound n ^ (n + 1) := by
    rw [Nat.mul_pow, ← dependenceBound, Nat.pow_succ, Nat.mul_comm]
  rw [he] at hp
  exact Nat.lt_of_le_of_lt hp (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))

theorem augmented_image_collision {n : Nat} (A : Fin n → Fin n → Int) (b : Fin n → Int)
    (hA : ∀ j i, (A j i).natAbs ≤ 3) (hb : ∀ j, (b j).natAbs ≤ 1) :
    ∃ u v : Fin (n + 1) → Nat, (∀ i, u i ≤ dependenceBound n) ∧
      (∀ i, v i ≤ dependenceBound n) ∧ u ≠ v ∧ augmentedImage A b u = augmentedImage A b v := by
  let K := dependenceBound n
  let R := (3 * n + 1) * K
  have hmap (z : Fin (n + 1) → Nat) (hz : z ∈ IntegerBoxes.natBox (n + 1) K) :
      augmentedImage A b z ∈ IntegerBoxes.intBox n R := by
    apply IntegerBoxes.mem_int_box_of_bounds
    intro j
    have h := augmented_image_bound A b hA hb z ((IntegerBoxes.mem_nat_box z).mp hz) j
    change (augmentedImage A b z j).natAbs ≤ R at h
    omega
  have hlen : (IntegerBoxes.intBox n R).length < (IntegerBoxes.natBox (n + 1) K).length := by
    rw [IntegerBoxes.int_box_length, IntegerBoxes.nat_box_length]
    exact augmented_box_cardinality n
  obtain ⟨u, hu, v, hv, hne, he⟩ := IntegerBoxes.finite_pigeonhole
    (IntegerBoxes.natBox (n + 1) K) (IntegerBoxes.intBox n R) (augmentedImage A b)
    (IntegerBoxes.nat_box_nodup _ _) hmap hlen
  exact ⟨u, v, (IntegerBoxes.mem_nat_box u).mp hu, (IntegerBoxes.mem_nat_box v).mp hv, hne, he⟩

theorem integer_dot_sub {n : Nat} (a u v : Fin n → Int) :
    integerDot a (fun i => u i - v i) = integerDot a u - integerDot a v := by
  have aux (xs : List (Fin n)) :
      (xs.map (fun i => a i * (u i - v i))).sum =
        (xs.map (fun i => a i * u i)).sum - (xs.map (fun i => a i * v i)).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind
  exact aux (List.finRange n)

/-- A bounded nonzero integer dependence exists among the augmented columns. -/
theorem short_augmented_dependence {n : Nat} (A : Fin n → Fin n → Int) (b : Fin n → Int)
    (hA : ∀ j i, (A j i).natAbs ≤ 3) (hb : ∀ j, (b j).natAbs ≤ 1) :
    ∃ d : Fin n → Int, ∃ t : Int,
      ¬ ((∀ i, d i = 0) ∧ t = 0) ∧ (∀ i, (d i).natAbs ≤ dependenceBound n) ∧
      ∀ j, integerDot (A j) d + b j * t = 0 := by
  obtain ⟨u, v, hu, hv, hne, he⟩ := augmented_image_collision A b hA hb
  let d : Fin n → Int := fun i => (u i.succ : Int) - (v i.succ : Int)
  let t : Int := (u 0 : Int) - (v 0 : Int)
  refine ⟨d, t, ?_, ?_, ?_⟩
  · rintro ⟨hd, ht⟩
    apply hne
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp [t] at ht
      omega
    · have hh := hd j
      dsimp [d] at hh
      omega
  · intro i
    have h₁ := hu i.succ
    have h₂ := hv i.succ
    dsimp [d]
    omega
  · intro j
    have hh := congrFun he j
    change integerDot (A j) (fun i => (u i.succ : Int)) + b j * (u 0 : Int) =
      integerDot (A j) (fun i => (v i.succ : Int)) + b j * (v 0 : Int) at hh
    dsimp [d, t]
    rw [integer_dot_sub]
    grind

end IntegerCollision
end Paper2
