import Paper2.GeneralIndexBits
import Paper2.ManuscriptBitMeasure
import Paper2.ConstructionArithmeticBounds

/-!
The prepared active graph's branch-intermediate bounds are expressed in the
original general-capacity input. The original carrier includes vertex and
support labels, binary multiplicities, and all original binary capacities.
Clipping does not need any active hypothesis on that original input.

We use a coarse explicit polynomial, avoiding a claim that the new capacity
bit sum is equal to the old one. The sharper standalone-output I+2 bound is
already proved in GeneralIndexBits.
-/
namespace Paper2

/-- Original positive capacities, before clipping or isolate deletion. -/
def originalCapacityBits {n : Nat} (G : CapacityInput n) : Nat :=
  ((List.finRange n).map (fun v => (G.capacity v).log2+1)).sum

/-- The manuscript's rounded graph-data carrier on arbitrary-capacity input,
including the empty graph and original capacities above their degrees. -/
def originalCapacityDataSize {n : Nat} (G : CapacityInput n) : Nat :=
  (n+G.support.length)*((n+1).log2+1)+multiplicityInputBits G.support+originalCapacityBits G

/-- An explicit polynomial majorant using only original n, m and I. -/
def preparedGraphDataBudget {n : Nat} (G : CapacityInput n) : Nat :=
  (n+G.support.length)*(n+2)+multiplicityInputBits G.support+
    n*(multiplicityInputBits G.support+1)

theorem original_data_size_agrees {n : Nat} (G : CapacityInput n) (hne : G.support≠[]) :
    roundedGraphDataSize (G.toCompact hne)=originalCapacityDataSize G := rfl

/-- The original compact-size carrier used by preprocessing is also bounded
by the same general-input graph-data measure. -/
theorem original_compact_input_size_le_data {n : Nat} (G : CapacityInput n)
    (hne : G.support≠[]) :
    compactInputSize (G.toCompact hne)≤3*originalCapacityDataSize G+1 :=
  compact_input_size_le_graph_data (G.toCompact hne)

private theorem sum_bounded_by_length {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hf : ∀ x ∈ xs, f x≤B) : (xs.map f).sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := hf x (by simp)
    have ht := ih (fun y hy => hf y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem prepared_capacity_le_original_total {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P) (v : Fin P.vertexCount) :
    P.graph.capacity v≤totalMultiplicity G.support := by
  have h := (active_input_scalar_bounds P.graph P.active).2.1 v
  rw [prepared_capacity_input_total_multiplicity G P hp] at h
  exact h.2

theorem prepared_capacity_original_multiplicity_bits {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P) (v : Fin P.vertexCount) :
    magnitudeBitLength (P.graph.capacity v : Int)≤multiplicityInputBits G.support+1 :=
  input_scalar_magnitude_bits G.support _ (prepared_capacity_le_original_total G P hp v)

/-- At most n retained capacities, each using at most I+1 magnitude bits. -/
theorem prepared_capacity_bit_sum {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P) :
    capacityInputBits P.graph≤n*(multiplicityInputBits G.support+1) := by
  have h := sum_bounded_by_length (List.finRange P.vertexCount)
    (fun v => (P.graph.capacity v).log2+1) (multiplicityInputBits G.support+1)
    (fun v _ => prepared_capacity_original_multiplicity_bits G P hp v)
  simp only [List.length_finRange] at h
  have hm := Nat.mul_le_mul_right (multiplicityInputBits G.support+1)
    (prepared_capacity_input_dimensions G P hp).1
  exact Nat.le_trans h hm

/-- The prepared rounded graph-data size is polynomial in the original
structural dimensions and multiplicity encoding, even for enormous original f. -/
theorem prepared_rounded_graph_data_bound {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P) :
    roundedGraphDataSize P.graph≤preparedGraphDataBudget G := by
  have hd := prepared_capacity_input_dimensions G P hp
  have hi := prepared_capacity_input_multiplicity_bits G P hp
  have hc := prepared_capacity_bit_sum G P hp
  have hl := Nat.log2_le_self (P.vertexCount+1)
  have hm := Nat.mul_le_mul
    (show P.vertexCount+P.graph.support.length≤n+G.support.length by omega)
    (show (P.vertexCount+1).log2+1≤n+2 by omega)
  unfold roundedGraphDataSize preparedGraphDataBudget
  rw [hi]
  omega

theorem prepared_compact_input_size_bound {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P) :
    compactInputSize P.graph≤3*preparedGraphDataBudget G+1 := by
  have h := compact_input_size_le_graph_data P.graph
  have hr := prepared_rounded_graph_data_bound G P hp
  omega

theorem original_data_size_dominates_dimensions {n : Nat} (G : CapacityInput n) :
    n+G.support.length≤originalCapacityDataSize G := by
  have h := Nat.mul_le_mul_left (n+G.support.length)
    (show 1≤(n+1).log2+1 by omega)
  simp only [Nat.mul_one] at h
  unfold originalCapacityDataSize
  omega

theorem original_data_size_dominates_multiplicity_bits {n : Nat} (G : CapacityInput n) :
    multiplicityInputBits G.support≤originalCapacityDataSize G := by
  unfold originalCapacityDataSize
  omega

/-- A single original-input carrier dominates the explicit prepared budget.
The quadratic bound is deliberately coarse and needs no graph expansion. -/
theorem prepared_graph_data_budget_original_size {n : Nat} (G : CapacityInput n) :
    preparedGraphDataBudget G≤2*(originalCapacityDataSize G+2)^2 := by
  have hd := original_data_size_dominates_dimensions G
  have hi := original_data_size_dominates_multiplicity_bits G
  have hn : n≤originalCapacityDataSize G := by omega
  have hfirst := Nat.mul_le_mul hd (show n+2≤originalCapacityDataSize G+2 by omega)
  have hlast := Nat.mul_le_mul hn (show multiplicityInputBits G.support+1≤
    originalCapacityDataSize G+1 by omega)
  have hpoly : originalCapacityDataSize G*(originalCapacityDataSize G+2)+
      originalCapacityDataSize G+originalCapacityDataSize G*(originalCapacityDataSize G+1)≤
      2*(originalCapacityDataSize G+2)^2 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega
  unfold preparedGraphDataBudget
  omega

theorem prepared_rounded_graph_data_original_size {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P) :
    roundedGraphDataSize P.graph≤2*(originalCapacityDataSize G+2)^2 :=
  Nat.le_trans (prepared_rounded_graph_data_bound G P hp) (prepared_graph_data_budget_original_size G)

theorem prepared_compact_input_original_size {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P) :
    compactInputSize P.graph≤6*(originalCapacityDataSize G+2)^2+1 := by
  have h := compact_input_size_le_graph_data P.graph
  have hr := prepared_rounded_graph_data_original_size G P hp
  omega

/-- The complete branch integer budget, now measured against the original
arbitrary-capacity input rather than only the prepared graph. -/
theorem prepared_strong_branch_original_bits {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P) :
    strongBranchIntegerBits P.graph≤23328*(originalCapacityDataSize G+2)^6 := by
  have hb := strong_branch_graph_data_bit_bound P.graph
  have hr := prepared_rounded_graph_data_original_size G P hp
  have hsq : 2≤(originalCapacityDataSize G+2)^2 := by
    have h := Nat.pow_le_pow_left (show 2≤originalCapacityDataSize G+2 by omega) 2
    change 4≤(originalCapacityDataSize G+2)^2 at h
    omega
  have hpoly := Nat.mul_le_mul_left 864 (Nat.pow_le_pow_left
    (show roundedGraphDataSize P.graph+2≤3*(originalCapacityDataSize G+2)^2 by omega) 3)
  have he : 864*(3*(originalCapacityDataSize G+2)^2)^3=
      23328*(originalCapacityDataSize G+2)^6 := by
    rw [Nat.mul_pow,← Nat.pow_mul]
    change 864*(27*(originalCapacityDataSize G+2)^6)=_
    omega
  rw [he] at hpoly
  exact Nat.le_trans hb hpoly

/-- Accepted parameters and all trial queries inherit the original-input
polynomial bound through the existing complete-execution theorem. -/
theorem prepared_execution_original_input_bits (engine : LeastCutEngine) {n : Nat}
    (G : CapacityInput n) (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P)
    (j : DensityBranch) (hne : ∃ U, BranchDomain P.graph j U)
    (U : Shore P.vertexCount) (hU : BranchDomain P.graph j U) (q : StoredParameter)
    (hq : q ∈ storedExecutionParameters engine P.graph P.active j hne (strongBranchFuel P.graph)
      (standardBranchParameter P.graph P.active j U hU)
      (certifiedBranchOracle engine P.graph P.active j hne
        (standardBranchParameter P.graph P.active j U hU)))
    (z : Int) (hz : z.natAbs≤3*oracleIntegerBudget P.graph q) :
    signedBitLength z≤23328*(originalCapacityDataSize G+2)^6 :=
  Nat.le_trans (all_execution_intermediate_bits engine P.graph P.active j hne U hU q hq z hz)
    (prepared_strong_branch_original_bits G P hp)

/-- Explicit numerator/denominator bounds for every stored or trial parameter,
separately from the arithmetic budget for the oracle queried at it. -/
theorem prepared_execution_parameter_original_bits (engine : LeastCutEngine) {n : Nat}
    (G : CapacityInput n) (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P)
    (j : DensityBranch) (hne : ∃ U, BranchDomain P.graph j U)
    (U : Shore P.vertexCount) (hU : BranchDomain P.graph j U) (q : StoredParameter)
    (hq : q ∈ storedExecutionParameters engine P.graph P.active j hne (strongBranchFuel P.graph)
      (standardBranchParameter P.graph P.active j U hU)
      (certifiedBranchOracle engine P.graph P.active j hne
        (standardBranchParameter P.graph P.active j U hU))) :
    signedBitLength q.numerator≤23328*(originalCapacityDataSize G+2)^6 ∧
    magnitudeBitLength (q.denominator : Int)≤23328*(originalCapacityDataSize G+2)^6 := by
  have h := all_execution_parameter_bits engine P.graph P.active j hne U hU q hq
  have hb := prepared_strong_branch_original_bits G P hp
  exact ⟨Nat.le_trans h.1 hb,Nat.le_trans h.2 hb⟩

/-- The initial zero query, including empty-branch checks, has the same
original-input bound as all subsequent execution parameters. -/
theorem prepared_zero_query_original_input_bits {n : Nat} (G : CapacityInput n)
    (P : ActiveCapacityInput) (hp : prepareCapacityInput G=some P)
    (z : Int) (hz : z.natAbs≤3*oracleIntegerBudget P.graph zeroStoredParameter) :
    signedBitLength z≤23328*(originalCapacityDataSize G+2)^6 :=
  Nat.le_trans (zero_query_within_branch_bit_budget P.graph z hz)
    (prepared_strong_branch_original_bits G P hp)

end Paper2
