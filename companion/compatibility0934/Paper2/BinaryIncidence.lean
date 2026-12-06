import Paper2.BranchTransformations

/-!
The fixed binary incidence representation for the four transformed branches.

The coordinates are the n vertex-membership bits, the m support-edge crossing
bits in the supplied order, and one constant true bit. The dimension is
n + m + 1, independent of total expanded multiplicity. Integer coefficient
vectors and their dot products are explicit. This is a structural linear-form
representation, not a fractional solver or an operation-count theorem.
-/

namespace Paper2

abbrev FixedBinaryVector (dimension : Nat) := { bits : List Bool // bits.length = dimension }

def incidenceDimension {n : Nat} (G : CompactInstance n) : Nat :=
  n + G.support.length + 1

def incidenceBits {n : Nat} (G : CompactInstance n) (U : Shore n) : List Bool :=
  (List.finRange n).map U ++ (G.support.map (edgeCrosses U) ++ [true])

theorem incidence_bits_length {n : Nat} (G : CompactInstance n) (U : Shore n) :
    (incidenceBits G U).length = n + G.support.length + 1 := by
  simp [incidenceBits, Nat.add_assoc]

def incidenceVector {n : Nat} (G : CompactInstance n) (U : Shore n) :
    FixedBinaryVector (incidenceDimension G) :=
  ⟨incidenceBits G U, incidence_bits_length G U⟩

def binaryCoordinateValue (b : Bool) : Int := if b then 1 else 0

theorem binary_coordinate_zero_or_one (b : Bool) :
    binaryCoordinateValue b = 0 ∨ binaryCoordinateValue b = 1 := by
  cases b <;> simp [binaryCoordinateValue]

/-- Ordinary integer dot product against a Boolean vector interpreted in {0,1}. -/
def binaryDot : List Int → List Bool → Int
  | a :: as, b :: bs => a * binaryCoordinateValue b + binaryDot as bs
  | _, _ => 0

private theorem binary_dot_append (as cs : List Int) (bs ds : List Bool)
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

/-- Weighted Boolean membership is exactly summation over the selected records. -/
theorem binary_dot_map_filter {α : Type} (xs : List α) (w : α → Int) (p : α → Bool) :
    binaryDot (xs.map w) (xs.map p) = ((xs.filter p).map w).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [binaryDot, binaryCoordinateValue, hx, ih]

def packedCoefficients {n : Nat} (G : CompactInstance n)
    (vertex : Fin n → Int) (edge : SupportEdge n → Int) (constant : Int) : List Int :=
  (List.finRange n).map vertex ++ (G.support.map edge ++ [constant])

theorem packed_coefficients_length {n : Nat} (G : CompactInstance n)
    (vertex : Fin n → Int) (edge : SupportEdge n → Int) (constant : Int) :
    (packedCoefficients G vertex edge constant).length = incidenceDimension G := by
  simp [packedCoefficients, incidenceDimension, Nat.add_assoc]

/-- Evaluate the three coordinate blocks using actual filtered vertex and edge sums. -/
theorem packed_coefficient_evaluation {n : Nat} (G : CompactInstance n) (U : Shore n)
    (vertex : Fin n → Int) (edge : SupportEdge n → Int) (constant : Int) :
    binaryDot (packedCoefficients G vertex edge constant) (incidenceVector G U).val =
      ((selectedVertices U).map vertex).sum +
      ((boundaryEdges G.support U).map edge).sum + constant := by
  change binaryDot ((List.finRange n).map vertex ++ (G.support.map edge ++ [constant]))
    ((List.finRange n).map U ++ (G.support.map (edgeCrosses U) ++ [true])) = _
  rw [binary_dot_append _ _ _ _ (by simp), binary_dot_append _ _ _ _ (by simp),
    binary_dot_map_filter, binary_dot_map_filter]
  simp [binaryDot, binaryCoordinateValue, selectedVertices, boundaryEdges, Int.add_assoc]

private theorem sum_map_neg_int {α : Type} (xs : List α) (f : α → Int) :
    (xs.map (fun a => -f a)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Int.neg_add]

private theorem sum_map_sub_int {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun a => f a - g a)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_zero_int {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem vertex_capacity_sum_int {n : Nat} (G : CompactInstance n) (U : Shore n) :
    ((selectedVertices U).map (fun v => (G.capacity v : Int))).sum = branchS G U := by
  have h := sum_natCast_list ((selectedVertices U).map G.capacity)
  simpa [List.map_map, Function.comp_def, branchS, shoreCapacity] using h

private theorem vertex_degree_sum_int {n : Nat} (G : CompactInstance n) (U : Shore n) :
    ((selectedVertices U).map (fun v => (vertexDegree G.support v : Int))).sum = branchD G U := by
  have h := sum_natCast_list ((selectedVertices U).map (vertexDegree G.support))
  simpa [List.map_map, Function.comp_def, branchD, shoreDegreeSum] using h

private theorem edge_capacity_sum_int {n : Nat} (G : CompactInstance n) (U : Shore n) :
    ((boundaryEdges G.support U).map (fun e => (e.multiplicity : Int))).sum = branchB G U := by
  have h := sum_graph_integer_capacities G.support U
  simpa [graphIntegerCapacities, boundaryCapacities, List.map_map, Function.comp_def, branchB] using h

def branchCVertexCoefficient {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) : Fin n → Int :=
  match j with
  | .low0 | .low1 => fun v => G.capacity v
  | .high0 | .high1 => fun v => -(vertexDegree G.support v : Int)

def branchHVertexCoefficient {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) : Fin n → Int :=
  match j with
  | .low0 | .low1 => fun v => (vertexDegree G.support v : Int) - (G.capacity v : Int)
  | .high0 | .high1 => fun v => G.capacity v

def branchCConstant : DensityBranch → Int
  | .low0 => -1
  | .low1 => -2
  | .high0 => 0
  | .high1 => -2

def branchHConstant : DensityBranch → Int
  | .low0 => 1
  | .low1 => 0
  | .high0 => -1
  | .high1 => 0

/-- Explicit c-vector: vertex coefficients, q on support coordinates, and the constant. -/
def branchCCoefficients {n : Nat} (G : CompactInstance n) (j : DensityBranch) : List Int :=
  packedCoefficients G (branchCVertexCoefficient G j) (fun e => (e.multiplicity : Int))
    (branchCConstant j)

/-- Explicit h-vector: vertex coefficients, zero support coefficients, and the constant. -/
def branchHCoefficients {n : Nat} (G : CompactInstance n) (j : DensityBranch) : List Int :=
  packedCoefficients G (branchHVertexCoefficient G j) (fun _ => 0) (branchHConstant j)

theorem branch_c_coefficients_length {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    (branchCCoefficients G j).length = incidenceDimension G :=
  packed_coefficients_length G _ _ _

theorem branch_h_coefficients_length {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    (branchHCoefficients G j).length = incidenceDimension G :=
  packed_coefficients_length G _ _ _

/-- Each actual c_j(U) is an integer linear form in the fixed incidence vector. -/
theorem branch_c_incidence_linear_form {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) :
    binaryDot (branchCCoefficients G j) (incidenceVector G U).val = branchC G j U := by
  rw [branchCCoefficients, packed_coefficient_evaluation]
  cases j <;>
    simp [branchCVertexCoefficient, branchCConstant, branchC, sum_map_neg_int,
      vertex_capacity_sum_int, vertex_degree_sum_int, edge_capacity_sum_int] <;> omega

/-- Each actual h_j(U) is an integer linear form in the same fixed vector. -/
theorem branch_h_incidence_linear_form {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) :
    binaryDot (branchHCoefficients G j) (incidenceVector G U).val = branchH G j U := by
  rw [branchHCoefficients, packed_coefficient_evaluation]
  cases j <;>
    simp [branchHVertexCoefficient, branchHConstant, branchH, sum_map_sub_int,
      sum_map_zero_int, vertex_capacity_sum_int, vertex_degree_sum_int] <;> omega

/-- The fixed binary branch domain is the exact image of the shore domain.
There is no fractional iteration parameter in this definition. -/
def BranchBinaryDomain {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (x : FixedBinaryVector (incidenceDimension G)) : Prop :=
  ∃ U : Shore n, BranchDomain G j U ∧ incidenceVector G U = x

theorem incidence_vector_in_branch_domain {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (U : Shore n) (hU : BranchDomain G j U) :
    BranchBinaryDomain G j (incidenceVector G U) := ⟨U, hU, rfl⟩

/-- Every encoded point is realized by a shore, preserving both linear forms. -/
theorem branch_binary_domain_has_shore {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (x : FixedBinaryVector (incidenceDimension G))
    (hx : BranchBinaryDomain G j x) :
    ∃ U : Shore n, BranchDomain G j U ∧ incidenceVector G U = x ∧
      binaryDot (branchCCoefficients G j) x.val = branchC G j U ∧
      binaryDot (branchHCoefficients G j) x.val = branchH G j U := by
  obtain ⟨U, hU, rfl⟩ := hx
  exact ⟨U, hU, rfl, branch_c_incidence_linear_form G j U, branch_h_incidence_linear_form G j U⟩

theorem branch_binary_domain_nonempty_iff {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) :
    (∃ x : FixedBinaryVector (incidenceDimension G), BranchBinaryDomain G j x) ↔
      ∃ U : Shore n, BranchDomain G j U := by
  constructor
  · rintro ⟨_, U, hU, _⟩
    exact ⟨U, hU⟩
  · rintro ⟨U, hU⟩
    exact ⟨incidenceVector G U, incidence_vector_in_branch_domain G j U hU⟩

/-- The domain image preserves all numerator/denominator value pairs. -/
theorem branch_linear_value_pairs_iff {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (c h : Int) :
    (∃ U : Shore n, BranchDomain G j U ∧ branchC G j U = c ∧ branchH G j U = h) ↔
    ∃ x : FixedBinaryVector (incidenceDimension G), BranchBinaryDomain G j x ∧
      binaryDot (branchCCoefficients G j) x.val = c ∧
      binaryDot (branchHCoefficients G j) x.val = h := by
  constructor
  · rintro ⟨U, hU, hc, hh⟩
    exact ⟨incidenceVector G U, incidence_vector_in_branch_domain G j U hU,
      (branch_c_incidence_linear_form G j U).trans hc,
      (branch_h_incidence_linear_form G j U).trans hh⟩
  · rintro ⟨x, hx, hc, hh⟩
    obtain ⟨U, hU, _, hcu, hhu⟩ := branch_binary_domain_has_shore G j x hx
    exact ⟨U, hU, hcu.symm.trans hc, hhu.symm.trans hh⟩

/-- The previously proved positive denominator transfers to every point of the
fixed binary domain. Active is required here, but not for the linear identities. -/
theorem branch_binary_denominator_pos {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (x : FixedBinaryVector (incidenceDimension G))
    (hx : BranchBinaryDomain G j x) :
    0 < binaryDot (branchHCoefficients G j) x.val := by
  obtain ⟨U, hU, rfl⟩ := hx
  rw [branch_h_incidence_linear_form]
  exact branch_denominator_pos G ha j U hU

end Paper2
