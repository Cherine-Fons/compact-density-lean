import Paper2.WholeClassDomain

/-! The fixed K=n+2m+1 binary linear-form representation from Appendix B. -/

namespace Paper2.WholeClass

def dimension {n : Nat} (G : CompactInstance n) : Nat := n + 2*G.support.length + 1

def bits {n : Nat} (G : CompactInstance n) (p : Pair G) : List Bool :=
  (List.finRange n).map p.1 ++
    (G.support.map (edgeIsInternal p.1) ++
      ((List.finRange G.support.length).map p.2 ++ [true]))

def coefficientsA {n : Nat} (G : CompactInstance n) : List Int :=
  (List.finRange n).map (fun _ => 0) ++
    (G.support.map (fun e => 2*(e.multiplicity : Int)) ++
      ((List.finRange G.support.length).map (fun i => 2*((edgeAt G i).multiplicity : Int)) ++ [0]))

def coefficientsB {n : Nat} (G : CompactInstance n) : List Int :=
  (List.finRange n).map (fun v => (G.capacity v : Int)) ++
    (G.support.map (fun _ => 0) ++
      ((List.finRange G.support.length).map (fun i => ((edgeAt G i).multiplicity : Int)) ++ [-1]))

theorem bits_length {n : Nat} (G : CompactInstance n) (p : Pair G) :
    (bits G p).length = dimension G := by
  simp only [bits, dimension, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil]
  omega

theorem coefficients_a_length {n : Nat} (G : CompactInstance n) :
    (coefficientsA G).length = dimension G := by
  simp only [coefficientsA, dimension, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil]
  omega

theorem coefficients_b_length {n : Nat} (G : CompactInstance n) :
    (coefficientsB G).length = dimension G := by
  simp only [coefficientsB, dimension, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil]
  omega

theorem dimension_positive {n : Nat} (G : CompactInstance n) : 0 < dimension G := by
  unfold dimension
  omega

private theorem dot_append (as cs : List Int) (bs ds : List Bool)
    (hlen : as.length = bs.length) :
    binaryDot (as ++ cs) (bs ++ ds) = binaryDot as bs + binaryDot cs ds := by
  induction as generalizing bs with
  | nil =>
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst bs
    simp [binaryDot]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ht : as.length = bs.length := by simpa using hlen
      simp only [List.cons_append, binaryDot, ih bs ht]
      omega

private theorem zero_dot {α : Type} (xs : List α) (p : α → Bool) :
    binaryDot (xs.map (fun _ => 0)) (xs.map p) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [binaryDot, ih]

private theorem nat_weight_dot {α : Type} (xs : List α) (w : α → Nat) (p : α → Bool) :
    binaryDot (xs.map fun a => (w a : Int)) (xs.map p) = (((xs.filter p).map w).sum : Int) := by
  rw [binary_dot_map_filter]
  have hh := sum_natCast_list ((xs.filter p).map w)
  simpa only [List.map_map, Function.comp_def] using hh

private theorem twice_nat_weight_dot {α : Type} (xs : List α) (w : α → Nat) (p : α → Bool) :
    binaryDot (xs.map fun a => 2*(w a : Int)) (xs.map p) = 2*(((xs.filter p).map w).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [binaryDot, binaryCoordinateValue, hp, ih, Int.natCast_add] <;> omega

theorem internal_filter_sum {n : Nat} (es : List (SupportEdge n)) (U : Shore n) :
    ((es.filter (edgeIsInternal U)).map SupportEdge.multiplicity).sum = internalMultiplicity es U := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases he : edgeIsInternal U e <;>
      simp [internalMultiplicity, edgeInternalCount, he] at * <;> omega

theorem a_linear_form {n : Nat} (G : CompactInstance n) (p : Pair G) :
    binaryDot (coefficientsA G) (bits G p) = A G p := by
  unfold coefficientsA bits
  rw [dot_append _ _ _ _ (by simp), dot_append _ _ _ _ (by simp),
    dot_append _ _ _ _ (by simp), zero_dot, twice_nat_weight_dot,
    twice_nat_weight_dot, internal_filter_sum]
  simp only [binaryDot, binaryCoordinateValue, ite_true]
  unfold A selectedQ
  omega

theorem b_linear_form {n : Nat} (G : CompactInstance n) (p : Pair G) :
    binaryDot (coefficientsB G) (bits G p) = B G p := by
  unfold coefficientsB bits
  rw [dot_append _ _ _ _ (by simp), dot_append _ _ _ _ (by simp),
    dot_append _ _ _ _ (by simp), nat_weight_dot, zero_dot, nat_weight_dot]
  simp only [binaryDot, binaryCoordinateValue, ite_true]
  unfold B selectedQ shoreCapacity selectedVertices
  omega

def vector {n : Nat} (G : CompactInstance n) (p : Pair G) : FixedBinaryVector (dimension G) :=
  ⟨bits G p, bits_length G p⟩

/-- Both forms use the same binary vector and dimension, independently of t. -/
theorem fixed_binary_forms {n : Nat} (G : CompactInstance n) :
    (coefficientsA G).length = dimension G ∧
    (coefficientsB G).length = dimension G ∧
    ∀ p : Pair G, (bits G p).length = dimension G ∧
      binaryDot (coefficientsA G) (bits G p) = A G p ∧
      binaryDot (coefficientsB G) (bits G p) = B G p := by
  exact ⟨coefficients_a_length G, coefficients_b_length G,
    fun p => ⟨bits_length G p, a_linear_form G p, b_linear_form G p⟩⟩

end Paper2.WholeClass
