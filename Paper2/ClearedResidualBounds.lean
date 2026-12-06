import Paper2.BranchSizeBounds

/-!
The exact integer coefficients of a cleared branch residual, and magnitude
bounds derived from compact graph data. B is a natural denominator; its positive
hypothesis is used only where the parameter interpretation requires it.
-/

namespace Paper2

/-- The vertex coefficient after clearing the rational parameter A/B. -/
def clearedResidualCoefficient {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) : Fin n → Int :=
  match j with
  | .low0 | .low1 => fun v =>
      (A + (B : Int)) * (G.capacity v : Int) - A * (vertexDegree G.support v : Int)
  | .high0 | .high1 => fun v =>
      -(B : Int) * (vertexDegree G.support v : Int) - A * (G.capacity v : Int)

/-- The branch-dependent constant retained in exact cut-value recovery. -/
def clearedResidualConstant (j : DensityBranch) (A : Int) (B : Nat) : Int :=
  match j with
  | .low0 => -(A + (B : Int))
  | .low1 => -2 * (B : Int)
  | .high0 => A
  | .high1 => -2 * (B : Int)

/-- Magnitude of all signed vertex coefficients, before sign routing. -/
def clearedCoefficientMagnitudeSum {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) : Nat :=
  ((List.finRange n).map (fun v => (clearedResidualCoefficient G j A B v).natAbs)).sum

/-- Total capacity of the negative spokes, expressed without integer subtraction. -/
def clearedNegativeShift {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) : Nat :=
  ((List.finRange n).map (fun v =>
    if clearedResidualCoefficient G j A B v < 0 then
      (clearedResidualCoefficient G j A B v).natAbs else 0)).sum


private theorem sum_map_add_int {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun v => f v + g v)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_sub_int {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun v => f v - g v)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_mul_int {α : Type} (xs : List α) (k : Int) (f : α → Int) :
    (xs.map (fun v => k * f v)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

private theorem selected_capacity_sum_int {n : Nat} (G : CompactInstance n) (U : Shore n) :
    ((selectedVertices U).map (fun v => (G.capacity v : Int))).sum = branchS G U := by
  simpa [List.map_map, Function.comp_def, branchS, shoreCapacity] using
    sum_natCast_list ((selectedVertices U).map G.capacity)

private theorem selected_degree_sum_int {n : Nat} (G : CompactInstance n) (U : Shore n) :
    ((selectedVertices U).map (fun v => (vertexDegree G.support v : Int))).sum = branchD G U := by
  simpa [List.map_map, Function.comp_def, branchD, shoreDegreeSum] using
    sum_natCast_list ((selectedVertices U).map (vertexDegree G.support))

/-- Exact scalar-to-vertex expansion used to recover residuals from routed cuts. -/
theorem cleared_residual_vertex_sum {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (U : Shore n) :
    (B : Int) * branchC G j U - A * branchH G j U =
      (B : Int) * branchB G U +
      ((selectedVertices U).map (clearedResidualCoefficient G j A B)).sum +
      clearedResidualConstant j A B := by
  cases j <;>
    dsimp [clearedResidualCoefficient, clearedResidualConstant, branchC, branchH] <;>
    simp only [sum_map_sub_int, sum_map_mul_int, selected_capacity_sum_int, selected_degree_sum_int] <;>
    grind

/-- A single vertex degree counts each incident support record at most once. -/
theorem vertex_degree_le_total {n : Nat} (es : List (SupportEdge n)) (v : Fin n) :
    vertexDegree es v ≤ totalMultiplicity es := by
  induction es with
  | nil => simp [vertexDegree, totalMultiplicity]
  | cons e es ih =>
    simp only [vertexDegree, totalMultiplicity, List.map_cons, List.sum_cons] at *
    split <;> omega

/-- Pointwise bounds can be summed over an explicitly supplied list. -/
theorem sum_map_le_pointwise_nat {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ v ∈ xs, f v ≤ g v) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_map_mul_nat {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    (xs.map (fun v => k * f v)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons v vs ih => simp [ih, Nat.mul_add]

/-- Sum of the cached mathematical degrees over the full input vertex order. -/
theorem all_vertex_degrees_sum {n : Nat} (es : List (SupportEdge n)) :
    ((List.finRange n).map (vertexDegree es)).sum = 2 * totalMultiplicity es := by
  have h := whole_shore_degree_sum es
  unfold shoreDegreeSum selectedVertices wholeShore at h
  rw [List.filter_eq_self.mpr (by intro v _; rfl)] at h
  exact h

private theorem lower_coefficient_natAbs_le (A : Int) (B f d : Nat) (hfd : f ≤ d) :
    ((A + (B : Int)) * (f : Int) - A * (d : Int)).natAbs ≤ (A.natAbs + B) * d := by
  have he : (A + (B : Int)) * (f : Int) - A * (d : Int) =
      (B : Int) * (f : Int) - A * ((d - f : Nat) : Int) := by
    rw [Int.ofNat_sub hfd]
    grind
  rw [he]
  have h := Int.natAbs_sub_le ((B : Int) * (f : Int)) (A * ((d - f : Nat) : Int))
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hb := Nat.mul_le_mul_left B hfd
  have ha := Nat.mul_le_mul_left A.natAbs (Nat.sub_le d f)
  calc
    ((B : Int) * (f : Int) - A * ((d - f : Nat) : Int)).natAbs
        ≤ B * f + A.natAbs * (d - f) := h
    _ ≤ B * d + A.natAbs * d := Nat.add_le_add hb ha
    _ = (A.natAbs + B) * d := by simp [Nat.add_mul, Nat.add_comm]

private theorem upper_coefficient_natAbs_le (A : Int) (B f d : Nat) (hfd : f ≤ d) :
    (-(B : Int) * (d : Int) - A * (f : Int)).natAbs ≤ (A.natAbs + B) * d := by
  have h := Int.natAbs_sub_le (-(B : Int) * (d : Int)) (A * (f : Int))
  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at h
  have ha := Nat.mul_le_mul_left A.natAbs hfd
  calc
    (-(B : Int) * (d : Int) - A * (f : Int)).natAbs ≤ B * d + A.natAbs * f := h
    _ ≤ B * d + A.natAbs * d := Nat.add_le_add_left ha _
    _ = (A.natAbs + B) * d := by simp [Nat.add_mul, Nat.add_comm]

/-- Uniform coefficient bound, retaining the per-vertex degree for summation. -/
theorem cleared_coefficient_natAbs_le_degree {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) (v : Fin n) :
    (clearedResidualCoefficient G j A B v).natAbs ≤
      (A.natAbs + B) * vertexDegree G.support v := by
  cases j with
  | low0 | low1 => exact lower_coefficient_natAbs_le A B _ _ (ha v)
  | high0 | high1 => exact upper_coefficient_natAbs_le A B _ _ (ha v)

theorem cleared_coefficient_natAbs_le_total {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) (v : Fin n) :
    (clearedResidualCoefficient G j A B v).natAbs ≤
      (A.natAbs + B) * totalMultiplicity G.support :=
  Nat.le_trans (cleared_coefficient_natAbs_le_degree G ha j A B v)
    (Nat.mul_le_mul_left _ (vertex_degree_le_total _ _))

/-- Sum all routed-spoke magnitudes using the actual degree sum 2Q. -/
theorem cleared_coefficient_magnitude_sum_le {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) :
    clearedCoefficientMagnitudeSum G j A B ≤
      (A.natAbs + B) * (2 * totalMultiplicity G.support) := by
  have h := sum_map_le_pointwise_nat (List.finRange n)
    (fun v => (clearedResidualCoefficient G j A B v).natAbs)
    (fun v => (A.natAbs + B) * vertexDegree G.support v)
    (fun v _ => cleared_coefficient_natAbs_le_degree G ha j A B v)
  rw [sum_map_mul_nat, all_vertex_degrees_sum] at h
  exact h

/-- The negative-spoke shift is at most the total spoke magnitude. -/
theorem cleared_negative_shift_le_magnitude_sum {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    clearedNegativeShift G j A B ≤ clearedCoefficientMagnitudeSum G j A B := by
  apply sum_map_le_pointwise_nat
  intro v _
  split <;> omega

theorem cleared_negative_shift_le {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) :
    clearedNegativeShift G j A B ≤ (A.natAbs + B) * (2 * totalMultiplicity G.support) :=
  Nat.le_trans (cleared_negative_shift_le_magnitude_sum G j A B)
    (cleared_coefficient_magnitude_sum_le G ha j A B)

/-- The branch-dependent additive constant has a parameter-only magnitude bound. -/
theorem cleared_constant_natAbs_le (j : DensityBranch) (A : Int) (B : Nat) :
    (clearedResidualConstant j A B).natAbs ≤ A.natAbs + 2 * B := by
  have h := Int.natAbs_add_le A (B : Int)
  simp only [Int.natAbs_natCast] at h
  cases j <;> simp [clearedResidualConstant, Int.natAbs_mul, Int.natAbs_neg] <;> omega

/-- Uniform total capacity budget for the support edges and all sign-routed spokes. -/
theorem cleared_support_and_spokes_budget {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) :
    B * totalMultiplicity G.support + clearedCoefficientMagnitudeSum G j A B ≤
      (2 * A.natAbs + 3 * B) * totalMultiplicity G.support := by
  have h := cleared_coefficient_magnitude_sum_le G ha j A B
  have he : B * totalMultiplicity G.support + (A.natAbs + B) * (2 * totalMultiplicity G.support) =
      (2 * A.natAbs + 3 * B) * totalMultiplicity G.support := by grind
  calc
    _ ≤ B * totalMultiplicity G.support + (A.natAbs + B) * (2 * totalMultiplicity G.support) :=
      Nat.add_le_add_left h _
    _ = _ := he

/-- The cleared branch residual has a magnitude bound in A, B and Q. -/
theorem cleared_residual_natAbs_le {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) (U : Shore n)
    (hU : BranchDomain G j U) :
    ((B : Int) * branchC G j U - A * branchH G j U).natAbs ≤
      B * (3 * totalMultiplicity G.support + 2) +
      A.natAbs * (2 * totalMultiplicity G.support + 1) := by
  have h := Int.natAbs_sub_le ((B : Int) * branchC G j U) (A * branchH G j U)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hc := Nat.mul_le_mul_left B (branch_c_natAbs_le G ha j U)
  have hh := Nat.mul_le_mul_left A.natAbs (branch_h_natAbs_le G ha j U hU)
  exact Nat.le_trans h (Nat.add_le_add hc hh)

end Paper2
