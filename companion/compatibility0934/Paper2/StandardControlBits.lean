import Paper2.StandardBranchFuel
import Paper2.StandardRunTrace
import Paper2.ManuscriptBitMeasure

/-! Literal dimension, logarithm-setup and countdown integers for Appendix A.
These bounds cover the listed arithmetic controls and explicit execution
traces. They do not assert bounds for arbitrary native compiler/runtime data. -/
namespace Paper2

/-- The arithmetic values occurring while constructing the support-only fuel. -/
def standardFuelSetupValues {n : Nat} (G : CompactInstance n) : List Nat :=
  let M := incidenceDimension G
  let D := 2*M*M
  let lg := (9*D).log2
  [n,G.support.length,n+G.support.length,M,2*M,D,9*D,lg,D+1,lg+1,
    2*(D+1),2*(D+1)*(lg+1),standardBranchFuel G]

private theorem standard_fuel_setup_equation {n : Nat} (G : CompactInstance n) :
    standardBranchFuel G =
      2*(2*incidenceDimension G*incidenceDimension G+1)*
        ((9*(2*incidenceDimension G*incidenceDimension G)).log2+1)+2 := by
  simp [standardBranchFuel,DKNV.twoStepDimensionBound,DKNV.geometricDimensionBound,Nat.mul_assoc]

theorem standard_fuel_setup_value_bound {n : Nat} (G : CompactInstance n)
    (z : Nat) (hz : z ∈ standardFuelSetupValues G) :
    z ≤ 200*(incidenceDimension G)^3 := by
  let M := incidenceDimension G
  let D := 2*M*M
  let lg := (9*D).log2
  have hM : 1≤M := by unfold M incidenceDimension; omega
  have hn : n≤M := by unfold M incidenceDimension; omega
  have hm : G.support.length≤M := by unfold M incidenceDimension; omega
  have hnm : n+G.support.length≤M := by unfold M incidenceDimension; omega
  have hsquare := Nat.mul_le_mul_left M hM
  have hcube := Nat.mul_le_mul_left (M*M) hM
  simp only [Nat.mul_one] at hsquare hcube
  have hcube' : M*M≤M^3 := by simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hcube
  have hD : D≤2*(M^3) := by
    have hb := Nat.mul_le_mul_left 2 hcube'
    simpa only [D,Nat.mul_assoc] using hb
  have h9 : 9*D≤18*(M^3) := by omega
  have hl : lg≤9*D := Nat.log2_le_self _
  have hf := standard_branch_fuel_polynomial G
  have he := standard_fuel_setup_equation G
  change standardBranchFuel G = 2*(D+1)*(lg+1)+2 at he
  have hK : 1≤lg+1 := by omega
  have hfac : 1≤2*(D+1) := by omega
  have hleft := Nat.mul_le_mul_left (2*(D+1)) hK
  have hright := Nat.mul_le_mul_right (lg+1) hfac
  simp only [Nat.mul_one,Nat.one_mul] at hleft hright
  change z≤200*M^3
  change z∈[n,G.support.length,n+G.support.length,M,2*M,D,9*D,lg,D+1,lg+1,
    2*(D+1),2*(D+1)*(lg+1),standardBranchFuel G] at hz
  have hf' : standardBranchFuel G+2≤200*M^3 := hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem signed_nat_bits_le (z : Nat) : signedBitLength (z : Int) ≤ z+2 := by
  change z.log2+1+1≤z+2
  have h := Nat.log2_le_self z
  omega

/-- A deliberately coarse polynomial suffices for these small control values. -/
theorem standard_control_integer_bits {n : Nat} (G : CompactInstance n)
    (z : Nat) (hz : z≤200*(incidenceDimension G)^3) :
    signedBitLength (z : Int) ≤ 200*(compactInputSize G)^3+2 := by
  have h := signed_nat_bits_le z
  have hm := Nat.pow_le_pow_left (compact_input_dominates_dimension G) 3
  have hb := Nat.mul_le_mul_left 200 hm
  omega

theorem standard_fuel_setup_bits {n : Nat} (G : CompactInstance n)
    (z : Nat) (hz : z∈standardFuelSetupValues G) :
    signedBitLength (z : Int) ≤ 200*(compactInputSize G)^3+2 :=
  standard_control_integer_bits G z (standard_fuel_setup_value_bound G z hz)

theorem standard_countdown_bits {n : Nat} (G : CompactInstance n) (k : Nat)
    (hk : k≤standardBranchFuel G) :
    signedBitLength (k : Int) ≤ 200*(compactInputSize G)^3+2 := by
  have hf := standard_branch_fuel_polynomial G
  exact standard_control_integer_bits G k (by omega)

/-- The formal operation-accounting total returned by the actual setup function
is included separately; its larger constant does not affect polynomial bits. -/
theorem standard_fuel_counted_control_bits {n : Nat} (G : CompactInstance n) :
    signedBitLength ((StandardRAM.fuelCounted G).1 : Int) ≤ 200*(compactInputSize G)^3+2 ∧
    signedBitLength ((StandardRAM.fuelCounted G).2 : Int) ≤ 8000*(compactInputSize G)^3+2 := by
  constructor
  · rw [StandardRAM.fuel_counted_value]
    exact standard_countdown_bits G _ (by omega)
  · have hc := StandardRAM.fuel_counted_operations G
    have hf := standard_branch_fuel_polynomial G
    have hm := Nat.pow_le_pow_left (compact_input_dominates_dimension G) 3
    have hb := Nat.mul_le_mul_left 200 hm
    have hbits := signed_nat_bits_le (StandardRAM.fuelCounted G).2
    omega

/-- Exact recursive argument sequence of BranchRAM.log2Counted. -/
def standardLogArguments (v : Nat) : List Nat :=
  if h : 2≤v then v :: standardLogArguments (v/2) else [v]
termination_by v
decreasing_by exact Nat.log2_terminates v h

theorem standard_log_argument_le (v t : Nat) (ht : t∈standardLogArguments v) : t≤v := by
  rw [standardLogArguments] at ht
  split at ht
  · rcases List.mem_cons.mp ht with he | ht
    · omega
    · have hs := standard_log_argument_le (v/2) t ht
      have hd := Nat.div_le_self v 2
      omega
  · have he := List.mem_singleton.mp ht
    omega
termination_by v
decreasing_by exact Nat.log2_terminates v ‹2≤v›

/-- Every argument and returned partial log value of the setup logarithm has
polynomial bits, as does its explicit operation-accounting total. -/
theorem standard_log_trace_control_bits {n : Nat} (G : CompactInstance n) (t : Nat)
    (ht : t∈standardLogArguments (9*(2*incidenceDimension G*incidenceDimension G))) :
    signedBitLength (t : Int) ≤ 200*(compactInputSize G)^3+2 ∧
    signedBitLength ((BranchRAM.log2Counted t).1 : Int) ≤ 200*(compactInputSize G)^3+2 ∧
    signedBitLength ((BranchRAM.log2Counted t).2 : Int) ≤ 8000*(compactInputSize G)^3+2 := by
  have harg := standard_log_argument_le _ t ht
  have hv : 9*(2*incidenceDimension G*incidenceDimension G)∈standardFuelSetupValues G := by
    simp [standardFuelSetupValues]
  have hb := standard_fuel_setup_value_bound G _ hv
  have ht' : t≤200*(incidenceDimension G)^3 := by omega
  refine ⟨standard_control_integer_bits G t ht',?_,?_⟩
  · rw [BranchRAM.log2_counted_value]
    have hlog := Nat.log2_le_self t
    exact standard_control_integer_bits G _ (by omega)
  · rw [BranchRAM.log2_counted_operations]
    have hlog := Nat.log2_le_self t
    have hbits := signed_nat_bits_le (4*t.log2+2)
    have hM : 1≤compactInputSize G := by
      have hd := compact_input_dominates_dimension G
      unfold incidenceDimension at hd
      omega
    have hcube : 1≤(compactInputSize G)^3 := Nat.one_le_pow _ _ hM
    have hpow := Nat.pow_le_pow_left (compact_input_dominates_dimension G) 3
    have hs := Nat.mul_le_mul_left 200 hpow
    omega

/-- Literal countdown inputs of standardStoredLoop, including its zero-fuel
base call when the supplied budget is exhausted. -/
def standardLoopCountdowns (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    Nat → StoredParameter → List Nat
  | 0, _ => [0]
  | fuel+1, p =>
    let x := certifiedBranchOracle engine G ha j hne p
    if clearedResidual G j p.numerator p.denominator x.val = 0 then [fuel+1]
    else (fuel+1) :: standardLoopCountdowns engine G ha j hne fuel
      (standardBranchParameter G ha j x.val x.property)

theorem standard_loop_countdown_le (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (fuel : Nat) (p : StoredParameter) (k : Nat)
    (hk : k∈standardLoopCountdowns engine G ha j hne fuel p) : k≤fuel := by
  induction fuel generalizing p with
  | zero => simp [standardLoopCountdowns] at hk; omega
  | succ fuel ih =>
    unfold standardLoopCountdowns at hk
    dsimp only at hk
    split at hk
    · have he := List.mem_singleton.mp hk
      omega
    · rcases List.mem_cons.mp hk with he | ht
      · omega
      · have hi := ih _ ht
        omega

theorem standard_loop_countdown_trace_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch)
    (hne : ∃ U, BranchDomain G j U) (p : StoredParameter) (k : Nat)
    (hk : k∈standardLoopCountdowns engine G ha j hne (standardBranchFuel G) p) :
    signedBitLength (k : Int) ≤ 200*(compactInputSize G)^3+2 :=
  standard_countdown_bits G k (standard_loop_countdown_le engine G ha j hne _ p k hk)

theorem standard_control_graph_data_bound {n : Nat} (G : CompactInstance n) :
    200*(compactInputSize G)^3+2 ≤ 5400*(roundedGraphDataSize G+1)^3+2 := by
  have hinput := compact_input_size_le_graph_data G
  have hbase : compactInputSize G≤3*(roundedGraphDataSize G+1) := by omega
  have hp := Nat.pow_le_pow_left hbase 3
  have hm := Nat.mul_le_mul_left 200 hp
  have he : 200*(3*(roundedGraphDataSize G+1))^3 =
      5400*(roundedGraphDataSize G+1)^3 := by
    rw [Nat.mul_pow]
    grind
  rw [he] at hm
  omega


/-- Every one-based position or prefix count in the complete query trace,
including the initial feasibility query, has the same polynomial bound. -/
theorem standard_query_position_bits (engine : LeastCutEngine) {n : Nat}
    (G : CompactInstance n) (ha : Active G) (j : DensityBranch) (k : Nat)
    (hk : k≤(standardBranchQueriesWithFuel engine G ha j (standardBranchFuel G)).length) :
    signedBitLength (k : Int) ≤ 200*(compactInputSize G)^3+2 := by
  have hc := standard_branch_query_count engine G ha j (standardBranchFuel G)
  have hf := standard_branch_fuel_polynomial G
  exact standard_control_integer_bits G k (by omega)

/-- Partial support-length calls are bounded under their literal tail-length
invariant. Both the returned length and its operation-accounting value fit. -/
theorem standard_length_setup_control_bits {n : Nat} (G : CompactInstance n)
    (es : List (SupportEdge n)) (hlen : es.length≤G.support.length) :
    signedBitLength ((BranchRAM.lengthCounted es).1 : Int) ≤ 200*(compactInputSize G)^3+2 ∧
    signedBitLength ((BranchRAM.lengthCounted es).2 : Int) ≤ 200*(compactInputSize G)^3+2 := by
  have hm : G.support.length≤incidenceDimension G := by unfold incidenceDimension; omega
  have hd : 1≤incidenceDimension G := by unfold incidenceDimension; omega
  have hsq := Nat.mul_le_mul_left (incidenceDimension G) hd
  have hcube := Nat.mul_le_mul_left (incidenceDimension G*incidenceDimension G) hd
  simp only [Nat.mul_one] at hsq hcube
  have hc : incidenceDimension G≤(incidenceDimension G)^3 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    omega
  have hpos : 1≤(incidenceDimension G)^3 := Nat.one_le_pow _ _ hd
  constructor
  · rw [BranchRAM.length_counted_value]
    exact standard_control_integer_bits G _ (by omega)
  · rw [BranchRAM.length_counted_operations]
    exact standard_control_integer_bits G _ (by omega)

/-- Graph-data version of the larger accounting-value bound. -/
theorem standard_accounting_graph_data_bound {n : Nat} (G : CompactInstance n) :
    8000*(compactInputSize G)^3+2 ≤ 216000*(roundedGraphDataSize G+1)^3+2 := by
  have hinput := compact_input_size_le_graph_data G
  have hbase : compactInputSize G≤3*(roundedGraphDataSize G+1) := by omega
  have hp := Nat.pow_le_pow_left hbase 3
  have hm := Nat.mul_le_mul_left 8000 hp
  have he : 8000*(3*(roundedGraphDataSize G+1))^3 =
      216000*(roundedGraphDataSize G+1)^3 := by
    rw [Nat.mul_pow]
    grind
  rw [he] at hm
  omega

end Paper2
