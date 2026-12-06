import Paper2.OutputBitBounds

/-!
Bounds for intermediate integer operations, before any cancellation. In
particular the products used to construct each signed coefficient, the two
products of a direct cleared residual, and partial sums are bounded separately.
-/

namespace Paper2

theorem support_multiplicity_le_total {n : Nat} (es : List (SupportEdge n))
    (e : SupportEdge n) (he : e ∈ es) : e.multiplicity ≤ totalMultiplicity es := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | he
    · simp [totalMultiplicity]
    · have h := ih he
      change e.multiplicity ≤ a.multiplicity + totalMultiplicity es
      omega

/-- The actual compact scalar inputs satisfy these bounds under the active hypothesis. -/
theorem active_input_scalar_bounds {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (∀ e ∈ G.support, 0 < e.multiplicity ∧ e.multiplicity ≤ totalMultiplicity G.support) ∧
    (∀ v, 0 < G.capacity v ∧ G.capacity v ≤ totalMultiplicity G.support) ∧
    (∀ v, vertexDegree G.support v ≤ totalMultiplicity G.support) := by
  refine ⟨?_,?_,vertex_degree_le_total G.support⟩
  · intro e he
    exact ⟨e.multiplicity_pos,support_multiplicity_le_total G.support e he⟩
  · intro v
    exact ⟨G.capacity_pos v,Nat.le_trans (ha v) (vertex_degree_le_total G.support v)⟩

theorem input_scalar_magnitude_bits {n : Nat} (es : List (SupportEdge n)) (q : Nat)
    (hq : q ≤ totalMultiplicity es) :
    magnitudeBitLength (q : Int) ≤ multiplicityInputBits es + 1 := by
  have hp : q ≤ 2 ^ multiplicityInputBits es := by
    have h := total_multiplicity_input_power es
    omega
  have hlog := log2_monotone_of_le hp
  rw [Nat.log2_two_pow] at hlog
  simpa only [magnitudeBitLength,Int.natAbs_natCast] using Nat.add_le_add_right hlog 1

theorem active_input_scalar_bit_bounds {n : Nat} (G : CompactInstance n) (ha : Active G) :
    (∀ e ∈ G.support, magnitudeBitLength (e.multiplicity : Int) ≤ multiplicityInputBits G.support + 1) ∧
    (∀ v, magnitudeBitLength (G.capacity v : Int) ≤ multiplicityInputBits G.support + 1) ∧
    (∀ v, magnitudeBitLength (vertexDegree G.support v : Int) ≤ multiplicityInputBits G.support + 1) := by
  have h := active_input_scalar_bounds G ha
  exact ⟨fun e he => input_scalar_magnitude_bits _ _ (h.1 e he).2,
    fun v => input_scalar_magnitude_bits _ _ (h.2.1 v).2,
    fun v => input_scalar_magnitude_bits _ _ (h.2.2 v)⟩

/-- Nonnegative list sums do not hide larger partial sums. -/
theorem natural_prefix_sum_le (xs : List Nat) (k : Nat) : (xs.take k).sum ≤ xs.sum := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k => simpa only [List.take_succ_cons,List.sum_cons] using Nat.add_le_add_left (ih k) x

/-- A signed partial sum is bounded by the full sum of magnitudes. -/
theorem integer_mapped_prefix_magnitude_le (xs : List α) (f : α → Int) (k : Nat) :
    (((xs.take k).map f).sum).natAbs ≤ (xs.map (fun x => (f x).natAbs)).sum := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ht := ih k
      have ha := Int.natAbs_add_le (f x) (((xs.take k).map f).sum)
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons]
      omega

theorem integer_boundary_magnitude_sum_le {ys qs : List Int}
    (h : IntegerBoundaryBounds ys qs) :
    (ys.map Int.natAbs).sum ≤ (qs.map Int.natAbs).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons y q ys qs hy hq htail ih =>
    have habs : y.natAbs ≤ q.natAbs := by omega
    simp only [List.map_cons,List.sum_cons]
    omega

theorem admissible_count_prefix_bit_bound {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) (k : Nat) :
    magnitudeBitLength ((ys.take k).sum) ≤ multiplicityInputBits G.support + 1 := by
  have hp := integer_mapped_prefix_magnitude_le ys (fun z => z) k
  rw [List.map_id'] at hp
  have hs := integer_boundary_magnitude_sum_le hy.2.1
  have he : ((graphIntegerCapacities G.support U).map Int.natAbs).sum =
      boundaryMultiplicity G.support U := by
    simp only [graphIntegerCapacities,List.map_map,Function.comp_def,Int.natAbs_natCast]
    rw [List.map_id',sum_boundary_capacities]
  rw [he] at hs
  have hb := boundary_multiplicity_le_total G.support U
  have hlog := log2_monotone_of_le
    (Nat.le_trans hp (Nat.le_trans hs (Nat.le_trans hb
      (show totalMultiplicity G.support ≤ 2^multiplicityInputBits G.support from
        Nat.le_trans (Nat.le_succ _) (total_multiplicity_input_power G.support)))))
  rw [Nat.log2_two_pow] at hlog
  unfold magnitudeBitLength
  omega

/-- Every partial preprocessing sum has the same input-bit scale as its complete sum. -/
theorem input_prefix_sum_bit_bound {n : Nat} (es : List (SupportEdge n))
    (xs : List Nat) (k : Nat) (hs : xs.sum ≤ 2 * totalMultiplicity es) :
    magnitudeBitLength ((xs.take k).sum : Int) ≤ multiplicityInputBits es + 2 := by
  have ht := natural_prefix_sum_le xs k
  have hp := twice_total_multiplicity_input_power es
  have habs : (((xs.take k).sum : Int)).natAbs ≤ 2^(multiplicityInputBits es+1) := by
    simpa only [Int.natAbs_natCast] using Nat.le_trans ht (Nat.le_trans hs hp)
  have h := signed_bits_of_natAbs_power_bound _ _ habs
  unfold signedBitLength at h
  omega

/-- Concrete degree, shore-capacity, internal and boundary preprocessing sums. -/
theorem graph_preprocessing_prefix_bit_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (v : Fin n) (k : Nat) :
    magnitudeBitLength (((G.support.map (fun e =>
      (if e.u = v ∨ e.v = v then e.multiplicity else 0 : Nat))).take k).sum : Int) ≤
      multiplicityInputBits G.support + 2 ∧
    magnitudeBitLength ((((selectedVertices U).map G.capacity).take k).sum : Int) ≤
      multiplicityInputBits G.support + 2 ∧
    magnitudeBitLength (((G.support.map (edgeInternalCount U)).take k).sum : Int) ≤
      multiplicityInputBits G.support + 2 ∧
    magnitudeBitLength (((G.support.map (edgeBoundaryCount U)).take k).sum : Int) ≤
      multiplicityInputBits G.support + 2 := by
  have h := active_shore_size_bounds G ha U
  refine ⟨input_prefix_sum_bit_bound _ _ k ?_,
    input_prefix_sum_bit_bound _ _ k ?_,input_prefix_sum_bit_bound _ _ k ?_,
    input_prefix_sum_bit_bound _ _ k ?_⟩
  · have hd := vertex_degree_le_total G.support v
    change vertexDegree G.support v ≤ 2 * totalMultiplicity G.support
    omega
  · change shoreCapacity G U ≤ 2 * totalMultiplicity G.support
    omega
  · change internalMultiplicity G.support U ≤ 2 * totalMultiplicity G.support
    omega
  · change boundaryMultiplicity G.support U ≤ 2 * totalMultiplicity G.support
    omega

private theorem construction_budget_monomials (S Q : Nat) :
    S ≤ 10*S*(Q+1) ∧ 2*S ≤ 10*S*(Q+1) ∧
    S*Q ≤ 10*S*(Q+1) ∧ 2*S*Q ≤ 10*S*(Q+1) ∧
    4*S*Q ≤ 10*S*(Q+1) ∧
    S*(3*Q+2) ≤ 10*S*(Q+1) ∧ S*(2*Q+1) ≤ 10*S*(Q+1) := by
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  grind

/-- These are all multiplication/addition operands and products used in the
two coefficient formulas; the list includes both branches uniformly. -/
def coefficientConstructionIntermediates {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) (v : Fin n) : List Int :=
  [p.numerator, (p.denominator : Int), -(p.denominator : Int),
    p.numerator + (p.denominator : Int),
    (p.numerator + (p.denominator : Int)) * (G.capacity v : Int),
    p.numerator * (vertexDegree G.support v : Int),
    -(p.denominator : Int) * (vertexDegree G.support v : Int),
    p.numerator * (G.capacity v : Int), -2 * (p.denominator : Int)]

theorem coefficient_construction_intermediate_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (p : StoredParameter) (v : Fin n) (z : Int)
    (hz : z ∈ coefficientConstructionIntermediates G p v) :
    z.natAbs ≤ oracleIntegerBudget G p := by
  have hn : p.numerator.natAbs ≤ parameterHeight p := by unfold parameterHeight; omega
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  have hf : G.capacity v ≤ totalMultiplicity G.support :=
    Nat.le_trans (ha v) (vertex_degree_le_total G.support v)
  have hv := vertex_degree_le_total G.support v
  have hadd : (p.numerator + (p.denominator : Int)).natAbs ≤ 2 * parameterHeight p := by
    have h := Int.natAbs_add_le p.numerator (p.denominator : Int)
    simp only [Int.natAbs_natCast] at h
    omega
  have haf := Nat.mul_le_mul hadd hf
  have had := Nat.mul_le_mul hn hv
  have hbd := Nat.mul_le_mul hd hv
  have hnf := Nat.mul_le_mul hn hf
  have htwo := Nat.mul_le_mul_left 2 hd
  have hb := construction_budget_monomials (parameterHeight p) (totalMultiplicity G.support)
  simp only [coefficientConstructionIntermediates,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,
      show (2 : Int).natAbs = 2 from rfl]
  all_goals unfold oracleIntegerBudget
  all_goals omega

theorem coefficient_construction_intermediate_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (k : Nat) (p : StoredParameter)
    (hr : BranchParameterRun G ha j k p) (v : Fin n) (z : Int)
    (hz : z ∈ coefficientConstructionIntermediates G p v) :
    signedBitLength z ≤ (k+2)*(multiplicityInputBits G.support+5)+2 :=
  oracle_integer_bit_bound G ha j k p hr z
    (coefficient_construction_intermediate_bound G ha p v z hz)

theorem coefficient_prefix_magnitude_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (p : StoredParameter) (k : Nat) :
    (((List.finRange n).take k).map
      (clearedResidualCoefficient G j p.numerator p.denominator)).sum.natAbs ≤
      oracleIntegerBudget G p := by
  have hp := integer_mapped_prefix_magnitude_le (List.finRange n)
    (clearedResidualCoefficient G j p.numerator p.denominator) k
  have hs := cleared_coefficient_magnitude_sum_le G ha j p.numerator p.denominator
  have hn : p.numerator.natAbs ≤ parameterHeight p := by unfold parameterHeight; omega
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  have hmul := Nat.mul_le_mul_right (2*totalMultiplicity G.support)
    (show p.numerator.natAbs+p.denominator ≤ 2*parameterHeight p by omega)
  have hb := (construction_budget_monomials (parameterHeight p) (totalMultiplicity G.support)).2.2.2.2.1
  change _ ≤ clearedCoefficientMagnitudeSum G j p.numerator p.denominator at hp
  unfold oracleIntegerBudget
  grind

theorem negative_shift_prefix_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (p : StoredParameter) (k : Nat) :
    ((((List.finRange n).map (fun v =>
      if clearedResidualCoefficient G j p.numerator p.denominator v < 0 then
        (clearedResidualCoefficient G j p.numerator p.denominator v).natAbs else 0)).take k).sum) ≤
      oracleIntegerBudget G p := by
  exact Nat.le_trans (natural_prefix_sum_le _ k) (oracle_integer_budget_bounds G ha j p).2.1

theorem atomic_capacity_prefix_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (p : StoredParameter) (F : AtomicDescriptor n) (k : Nat) :
    ((((Cut.directedImage (encodedAtomicNetwork G j p.numerator p.denominator F)).map
      Flow.Arc.capacity).take k).sum) ≤ oracleIntegerBudget G p := by
  exact Nat.le_trans (natural_prefix_sum_le _ k) ((oracle_integer_budget_bounds G ha j p).2.2.2.1 F)

theorem residual_product_magnitude_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (p : StoredParameter) (U : Shore n)
    (hU : BranchDomain G j U) :
    ((p.denominator : Int)*branchC G j U).natAbs ≤ oracleIntegerBudget G p ∧
    (p.numerator*branchH G j U).natAbs ≤ oracleIntegerBudget G p := by
  have hn : p.numerator.natAbs ≤ parameterHeight p := by unfold parameterHeight; omega
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  have hc := Nat.mul_le_mul hd (branch_c_natAbs_le G ha j U)
  have hh := Nat.mul_le_mul hn (branch_h_natAbs_le G ha j U hU)
  have hb := construction_budget_monomials (parameterHeight p) (totalMultiplicity G.support)
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  unfold oracleIntegerBudget
  exact ⟨Nat.le_trans hc hb.2.2.2.2.2.1,Nat.le_trans hh hb.2.2.2.2.2.2⟩

theorem residual_product_bit_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (k : Nat) (p : StoredParameter)
    (hr : BranchParameterRun G ha j k p) (U : Shore n) (hU : BranchDomain G j U) :
    signedBitLength ((p.denominator : Int)*branchC G j U) ≤
      (k+2)*(multiplicityInputBits G.support+5)+2 ∧
    signedBitLength (p.numerator*branchH G j U) ≤
      (k+2)*(multiplicityInputBits G.support+5)+2 := by
  have h := residual_product_magnitude_bounds G ha j p U hU
  exact ⟨oracle_integer_bit_bound G ha j k p hr _ h.1,
    oracle_integer_bit_bound G ha j k p hr _ h.2⟩

theorem support_capacity_product_bound {n : Nat} (G : CompactInstance n)
    (p : StoredParameter) (e : SupportEdge n) (he : e ∈ G.support) :
    p.denominator * e.multiplicity ≤ oracleIntegerBudget G p := by
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  have hp := Nat.mul_le_mul hd (support_multiplicity_le_total G.support e he)
  exact Nat.le_trans hp
    (construction_budget_monomials (parameterHeight p) (totalMultiplicity G.support)).2.2.1

/-- The explicit additions/subtractions that construct every branch formula. -/
def branchConstructionIntermediates {n : Nat} (G : CompactInstance n)
    (U : Shore n) : List Int :=
  [branchS G U, branchB G U, branchD G U,
    branchS G U + branchB G U, branchS G U + branchB G U - 1,
    branchS G U + branchB G U - 2, branchB G U - branchD G U,
    branchB G U - branchD G U - 2, branchD G U + 1,
    branchD G U + 1 - branchS G U, branchD G U - branchS G U,
    branchS G U - 1, branchB G U - 1, 0, 1, 2]

theorem branch_construction_intermediate_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (z : Int)
    (hz : z ∈ branchConstructionIntermediates G U) :
    z.natAbs ≤ 3 * totalMultiplicity G.support + 2 := by
  have hb := active_branch_size_bounds G ha U
  simp only [branchConstructionIntermediates,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply natAbs_le_of_int_bounds <;> omega

theorem branch_construction_intermediate_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (z : Int)
    (hz : z ∈ branchConstructionIntermediates G U) :
    signedBitLength z ≤ multiplicityInputBits G.support + 4 := by
  have hb := branch_construction_intermediate_bound G ha U z hz
  have hp := Nat.mul_le_mul_left 4 (total_multiplicity_input_power G.support)
  have he : 4 * 2 ^ multiplicityInputBits G.support =
      2 ^ (multiplicityInputBits G.support + 2) := by
    rw [Nat.pow_add]
    omega
  rw [he] at hp
  have hzpow : z.natAbs ≤ 2 ^ (multiplicityInputBits G.support + 2) := by omega
  exact signed_bits_of_natAbs_power_bound z _ hzpow

/-- Arithmetic formed by the direct unreduced output constructor. -/
def outputConstructionIntermediates {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) : List Int :=
  [(internalMultiplicity G.support U : Int), ys.sum, (shoreCapacity G U : Int),
    (internalMultiplicity G.support U : Int) + ys.sum,
    2 * ((internalMultiplicity G.support U : Int) + ys.sum),
    (shoreCapacity G U : Int) + ys.sum,
    (shoreCapacity G U : Int) + ys.sum - 1]

theorem output_construction_intermediate_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys)
    (z : Int) (hz : z ∈ outputConstructionIntermediates G U ys) :
    0 ≤ z ∧ z.natAbs ≤ 2 * totalMultiplicity G.support := by
  have hs := admissible_output_sum_bounds G ha U ys hy
  have hg := active_shore_size_bounds G ha U
  have hd := admissible_denominator_pos G U ys hy
  simp only [outputConstructionIntermediates,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem output_construction_intermediate_bits {n : Nat} (G : CompactInstance n)
    (ha : Active G) (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys)
    (z : Int) (hz : z ∈ outputConstructionIntermediates G U ys) :
    signedBitLength z ≤ multiplicityInputBits G.support + 3 := by
  have hb := (output_construction_intermediate_bounds G ha U ys hy z hz).2
  exact signed_bits_of_natAbs_power_bound z _
    (Nat.le_trans hb (twice_total_multiplicity_input_power G.support))

/-- Inputs and results of each actual recursive allocator step. -/
def allocationIntermediates : List Nat → Nat → List Nat
  | [], t => [t]
  | q :: qs, t => [q,t,min q t,t-min q t] ++ allocationIntermediates qs (t-min q t)

theorem allocation_intermediate_bound (qs : List Nat) (t K : Nat)
    (hq : ∀ q ∈ qs, q ≤ K) (ht : t ≤ K) :
    ∀ z ∈ allocationIntermediates qs t, z ≤ K := by
  induction qs generalizing t with
  | nil => simpa only [allocationIntermediates,List.mem_singleton] using
      (show ∀ z, z = t → z ≤ K from fun z hz => hz ▸ ht)
  | cons q qs ih =>
    intro z hz
    have hqK := hq q (by simp)
    have hnext : t-min q t ≤ K := by omega
    have hi := ih (t-min q t) (fun r hr => hq r (by simp [hr])) hnext
    simp only [allocationIntermediates,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | hz
    · exact hqK
    · exact ht
    · omega
    · exact hnext
    · exact hi z hz

/-- The allocator invoked by witness reconstruction has no larger hidden target
or subtraction intermediate than the input's total multiplicity. -/
theorem graph_allocation_intermediate_bits {n : Nat} (G : CompactInstance n)
    (U : Shore n) (t : Int)
    (htb : t ≤ (boundaryMultiplicity G.support U : Int))
    (z : Nat) (hz : z ∈ allocationIntermediates
      ((graphIntegerCapacities G.support U).map Int.toNat) t.toNat) :
    magnitudeBitLength (z : Int) ≤ multiplicityInputBits G.support + 1 := by
  have hcap : ∀ q ∈ (graphIntegerCapacities G.support U).map Int.toNat,
      q ≤ totalMultiplicity G.support := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
    have hes : e ∈ G.support := (List.mem_filter.mp he).1
    exact support_multiplicity_le_total G.support e hes
  have hbound := boundary_multiplicity_le_total G.support U
  have ht : t.toNat ≤ totalMultiplicity G.support := by omega
  exact input_scalar_magnitude_bits _ _ (allocation_intermediate_bound _ _ _ hcap ht z hz)

end Paper2
