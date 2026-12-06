import Paper2.AtomicResidualSolver
import Paper2.ParameterBitBounds

/-! Bounds for the actual routed/contraction networks and every feasible flow
record. These are bounds on unreduced integers, independent of cancellation. -/
namespace Paper2
namespace Cut

def capacityMass (es : List (Edge V)) : Nat := (es.map Edge.capacity).sum

theorem capacity_mass_map (f : V → W) (es : List (Edge V)) :
    capacityMass (es.map (mapEdge f)) = capacityMass es := by
  simp [capacityMass,List.map_map,mapEdge,Function.comp_def]

theorem capacity_mass_append (es fs : List (Edge V)) :
    capacityMass (es++fs) = capacityMass es+capacityMass fs := by
  simp [capacityMass]

theorem directed_image_capacity_sum (es : List (Edge V)) :
    Flow.capacitySum (directedImage es) = 2*capacityMass es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [directedImage,List.flatMap_cons,directedPair,List.cons_append,List.nil_append]
    change e.capacity+(e.capacity+Flow.capacitySum (directedImage es)) = _
    rw [ih]
    simp only [capacityMass,List.map_cons,List.sum_cons]
    omega

theorem cut_capacity_le_mass (es : List (Edge V)) (U : V → Bool) :
    capacity es U ≤ capacityMass es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    change edgeValue U e+capacity es U ≤ e.capacity+capacityMass es
    unfold edgeValue
    split <;> omega

end Cut

theorem branch_network_capacity_mass {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    Cut.capacityMass (branchResidualNetwork G j A B) =
      B*totalMultiplicity G.support+clearedCoefficientMagnitudeSum G j A B := by
  have supportMass (es : List (SupportEdge n)) :
      Cut.capacityMass (es.map (supportCutEdge B)) = B*totalMultiplicity es := by
    induction es with
    | nil => simp [Cut.capacityMass,totalMultiplicity]
    | cons e es ih =>
      change B*e.multiplicity+Cut.capacityMass (es.map (supportCutEdge B)) = _
      rw [ih]
      simp [totalMultiplicity,Nat.mul_add]
  have spokeMass (vs : List (Fin n)) (γ : Fin n → Int) :
      Cut.capacityMass (vs.map (signedSpoke γ)) = (vs.map (fun v => (γ v).natAbs)).sum := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      change (signedSpoke γ v).capacity+Cut.capacityMass (vs.map (signedSpoke γ)) = _
      rw [ih]
      unfold signedSpoke
      split <;> rfl
  unfold branchResidualNetwork signRoutedEdges
  rw [Cut.capacity_mass_append,supportMass,spokeMass]
  rfl

theorem encoded_atomic_capacity_mass {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    Cut.capacityMass (encodedAtomicNetwork G j A B F) =
      B*totalMultiplicity G.support+clearedCoefficientMagnitudeSum G j A B := by
  rw [encodedAtomicNetwork,Cut.capacity_mass_map,atomicResidualNetwork,contractEdges,
    Cut.capacity_mass_map,branch_network_capacity_mass]

def oracleIntegerBudget {n : Nat} (G : CompactInstance n) (p : StoredParameter) : Nat :=
  10*parameterHeight p*(totalMultiplicity G.support+1)

private theorem arithmetic_budget_bounds (a b Q S : Nat) (ha : a ≤ S) (hb : b ≤ S) :
    (a+b)*Q ≤ 10*S*(Q+1) ∧ (a+b)*(2*Q) ≤ 10*S*(Q+1) ∧
    a+2*b ≤ 10*S*(Q+1) ∧ 2*(2*a+3*b)*Q ≤ 10*S*(Q+1) ∧
    b*(3*Q+2)+a*(2*Q+1) ≤ 10*S*(Q+1) := by
  have haQ := Nat.mul_le_mul_right Q ha
  have hbQ := Nat.mul_le_mul_right Q hb
  have hSQ : 0 ≤ S*Q := Nat.zero_le _
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at *
  grind

theorem oracle_integer_budget_bounds {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (p : StoredParameter) :
    (∀ v, (clearedResidualCoefficient G j p.numerator p.denominator v).natAbs ≤ oracleIntegerBudget G p) ∧
    clearedNegativeShift G j p.numerator p.denominator ≤ oracleIntegerBudget G p ∧
    (clearedResidualConstant j p.numerator p.denominator).natAbs ≤ oracleIntegerBudget G p ∧
    (∀ F, Flow.capacitySum (Cut.directedImage (encodedAtomicNetwork G j p.numerator p.denominator F)) ≤
      oracleIntegerBudget G p) ∧
    (∀ U, BranchDomain G j U → (clearedResidual G j p.numerator p.denominator U).natAbs ≤
      oracleIntegerBudget G p) := by
  have hn : p.numerator.natAbs ≤ parameterHeight p := by unfold parameterHeight; omega
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  have hb := arithmetic_budget_bounds p.numerator.natAbs p.denominator
    (totalMultiplicity G.support) (parameterHeight p) hn hd
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v
    exact Nat.le_trans (cleared_coefficient_natAbs_le_total G ha j _ _ v) hb.1
  · exact Nat.le_trans (cleared_negative_shift_le G ha j _ _) hb.2.1
  · exact Nat.le_trans (cleared_constant_natAbs_le j _ _) hb.2.2.1
  · intro F
    rw [Cut.directed_image_capacity_sum,encoded_atomic_capacity_mass]
    have hs := cleared_support_and_spokes_budget G ha j p.numerator p.denominator
    have hm := Nat.mul_le_mul_left 2 hs
    have he : 2*((2*p.numerator.natAbs+3*p.denominator)*totalMultiplicity G.support) =
        2*(2*p.numerator.natAbs+3*p.denominator)*totalMultiplicity G.support := by grind
    rw [he] at hm
    exact Nat.le_trans hm hb.2.2.2.1
  · intro U hU
    exact Nat.le_trans (cleared_residual_natAbs_le G ha j _ _ U hU) hb.2.2.2.2

theorem forced_network_capacity_mass {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) : Cut.capacityMass (encodedForcedCutEdges es I O) = Cut.capacityMass es := by
  rw [encodedForcedCutEdges,Cut.capacity_mass_map,forcedCutEdges,Cut.capacity_mass_map]

/-- Repeating forced contraction for a GR pair changes neither capacity mass
nor the bound on any feasible flow and residual record. -/
theorem ordinary_subproblem_capacity_budget {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (p : StoredParameter) (F : AtomicDescriptor n)
    (I O : List (Fin (contractEnumeration F.inside F.outside).vertices.length)) :
    Flow.capacitySum (Cut.directedImage
      (encodedForcedCutEdges (encodedAtomicNetwork G j p.numerator p.denominator F) I O)) ≤
      oracleIntegerBudget G p := by
  rw [Cut.directed_image_capacity_sum,forced_network_capacity_mass]
  have h := (oracle_integer_budget_bounds G ha j p).2.2.2.1 F
  simpa only [Cut.directed_image_capacity_sum] using h

theorem flow_and_residual_budget {V : Type} (entries : List (Flow.Entry V)) (K : Nat)
    (hk : Flow.capacitySum (Flow.network entries) ≤ K) :
    (∀ e ∈ entries, e.amount ≤ K) ∧ (∀ a ∈ Flow.residualArcs entries, a.capacity ≤ K) := by
  exact ⟨fun e he => Nat.le_trans (Flow.flow_amount_le_total entries e he) hk,
    fun a ha => Nat.le_trans (Flow.residual_capacity_le_total entries a ha) hk⟩

end Paper2
