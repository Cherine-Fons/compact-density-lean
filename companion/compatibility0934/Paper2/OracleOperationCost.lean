import Paper2.ExecutableResidualOracle
import Paper2.FlowEdmondsKarpCost

/-!
Actual cut-call counts and the concrete flow-operation component of the residual
oracle. Every charged flow call is the implemented Edmonds--Karp routine on the
actual contracted network. List construction, reindexing, parity evaluation and
shore recovery are accounted separately; these theorems do not suppress those
non-flow operations or claim that list idxOf is constant-time.
-/

namespace Paper2

theorem sum_uniform_nat_bound {α : Type} (xs : List α) (f : α → Nat) (K : Nat)
    (h : ∀ x ∈ xs, f x ≤ K) : (xs.map f).sum ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem encoded_forced_edge_count {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) : (encodedForcedCutEdges es I O).length = es.length := by
  simp [encodedForcedCutEdges, forcedCutEdges]

theorem encoded_atomic_edge_count {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    (encodedAtomicNetwork G j A B F).length = G.support.length+n := by
  simp only [encodedAtomicNetwork, List.length_map, atomicResidualNetwork,
    contracted_edge_count, branch_residual_edge_count]

def forcedCutFlowCalls {n : Nat} (I O : List (Fin n)) : Nat :=
  if ForcedDisjoint I O then 1 else 0

def parityCutFlowCalls {n : Nat} (I O : List (Fin n)) : Nat :=
  ((GR.orderedPairs n).map (fun p => forcedCutFlowCalls (p.1::I) (p.2::O))).sum

theorem parity_cut_flow_calls_le {n : Nat} (I O : List (Fin n)) :
    parityCutFlowCalls I O ≤ n*n := by
  have h := sum_uniform_nat_bound (GR.orderedPairs n)
    (fun p => forcedCutFlowCalls (p.1::I) (p.2::O)) 1
    (by intro p _; unfold forcedCutFlowCalls; split <;> omega)
  simpa only [parityCutFlowCalls, GR.ordered_pairs_length, Nat.mul_one] using h

def atomicFlowCalls {n : Nat} (F : AtomicDescriptor n) : Nat :=
  if ForcedDisjoint F.inside F.outside then
    let E := contractEnumeration F.inside F.outside
    parityCutFlowCalls [E.encode .source] [E.encode .sink]
  else 0

theorem atomic_flow_calls_le {n : Nat} (F : AtomicDescriptor n) :
    atomicFlowCalls F ≤ (n+2)*(n+2) := by
  unfold atomicFlowCalls
  split
  · have h := parity_cut_flow_calls_le
      [(contractEnumeration F.inside F.outside).encode .source]
      [(contractEnumeration F.inside F.outside).encode .sink]
    have hn := contract_enumeration_size F.inside F.outside
    exact Nat.le_trans h (Nat.mul_le_mul hn hn)
  · omega

def branchFlowCalls {n : Nat} (G : CompactInstance n) (j : DensityBranch) : Nat :=
  ((branchAtoms G j).map atomicFlowCalls).sum

theorem branch_flow_calls_le {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    branchFlowCalls G j ≤ (branchAtoms G j).length*((n+2)*(n+2)) :=
  sum_uniform_nat_bound _ _ _ (fun F _ => atomic_flow_calls_le F)

def atomicFamilyCarrier (n m : Nat) : Nat := 1+2*m*n+n+n*n*n+2*m

theorem all_branches_flow_calls_le {n : Nat} (G : CompactInstance n) :
    branchFlowCalls G .low0+branchFlowCalls G .low1+
      branchFlowCalls G .high0+branchFlowCalls G .high1 ≤
      atomicFamilyCarrier n G.support.length*((n+2)*(n+2)) := by
  have h0 := branch_flow_calls_le G .low0
  have h1 := branch_flow_calls_le G .low1
  have h2 := branch_flow_calls_le G .high0
  have h3 := branch_flow_calls_le G .high1
  have ha := Nat.mul_le_mul_right ((n+2)*(n+2)) (total_atomic_count_polynomial G)
  have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3
  have hs' : branchFlowCalls G .low0+branchFlowCalls G .low1+
      branchFlowCalls G .high0+branchFlowCalls G .high1 ≤
      ((branchAtoms G .low0).length+(branchAtoms G .low1).length+
        (branchAtoms G .high0).length+(branchAtoms G .high1).length)*((n+2)*(n+2)) := by
    simpa only [Nat.add_mul] using hs
  exact Nat.le_trans hs' ha

def ordinaryFlowBudget (n m : Nat) : Nat :=
  3240*((n+2)+(n+2)*(2*m)*(2*m))

theorem ordinary_flow_budget_mono {n N m M : Nat} (hn : n ≤ N) (hm : m ≤ M) :
    ordinaryFlowBudget n m ≤ ordinaryFlowBudget N M := by
  have hn' := Nat.add_le_add_right hn 2
  have hm' := Nat.mul_le_mul_left 2 hm
  exact Nat.mul_le_mul_left 3240
    (Nat.add_le_add hn' (Nat.mul_le_mul (Nat.mul_le_mul hn' hm') hm'))

def forcedCutFlowCharge {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) : Nat :=
  if ForcedDisjoint I O then
    let E := contractEnumeration I O
    Flow.edmondsKarpCharge (Cut.directedImage (encodedForcedCutEdges es I O))
      (E.encode .source) (E.encode .sink)
  else 0

theorem forced_cut_flow_charge_le {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) : forcedCutFlowCharge es I O ≤ ordinaryFlowBudget n es.length := by
  unfold forcedCutFlowCharge
  split
  · have h := Flow.edmonds_karp_charge_polynomial
      (Cut.directedImage (encodedForcedCutEdges es I O))
      ((contractEnumeration I O).encode .source) ((contractEnumeration I O).encode .sink)
    rw [Cut.directed_image_length, encoded_forced_edge_count] at h
    have hn := contract_enumeration_size I O
    have hm := Nat.mul_le_mul_left 3240
      (Nat.add_le_add hn (Nat.mul_le_mul_right (2*es.length)
        (Nat.mul_le_mul_right (2*es.length) hn)))
    exact Nat.le_trans h hm
  · exact Nat.zero_le _

def parityCutFlowCharge {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) : Nat :=
  ((GR.orderedPairs n).map (fun p => forcedCutFlowCharge es (p.1::I) (p.2::O))).sum

theorem parity_cut_flow_charge_le {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) :
    parityCutFlowCharge es I O ≤ n*n*ordinaryFlowBudget n es.length := by
  have h := sum_uniform_nat_bound (GR.orderedPairs n)
    (fun p => forcedCutFlowCharge es (p.1::I) (p.2::O)) (ordinaryFlowBudget n es.length)
    (fun p _ => forced_cut_flow_charge_le es (p.1::I) (p.2::O))
  simpa only [parityCutFlowCharge, GR.ordered_pairs_length] using h

def atomicFlowCharge {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) : Nat :=
  if ForcedDisjoint F.inside F.outside then
    let E := contractEnumeration F.inside F.outside
    parityCutFlowCharge (encodedAtomicNetwork G j A B F) [E.encode .source] [E.encode .sink]
  else 0

def atomicFlowBudget (n m : Nat) : Nat := (n+2)*(n+2)*ordinaryFlowBudget (n+2) (m+n)

theorem atomic_flow_charge_le {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    atomicFlowCharge G j A B F ≤ atomicFlowBudget n G.support.length := by
  unfold atomicFlowCharge
  split
  · have h := parity_cut_flow_charge_le (encodedAtomicNetwork G j A B F)
      [(contractEnumeration F.inside F.outside).encode .source]
      [(contractEnumeration F.inside F.outside).encode .sink]
    rw [encoded_atomic_edge_count] at h
    have hn := contract_enumeration_size F.inside F.outside
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hn hn)
      (ordinary_flow_budget_mono hn (Nat.le_refl (G.support.length+n)))
    exact Nat.le_trans h hm
  · exact Nat.zero_le _

def branchFlowCharge {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) : Nat := ((branchAtoms G j).map (atomicFlowCharge G j A B)).sum

theorem branch_flow_charge_le {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) :
    branchFlowCharge G j A B ≤ (branchAtoms G j).length*atomicFlowBudget n G.support.length :=
  sum_uniform_nat_bound _ _ _ (fun F _ => atomic_flow_charge_le G j A B F)

theorem all_branches_flow_charge_le {n : Nat} (G : CompactInstance n) (A : Int) (B : Nat) :
    branchFlowCharge G .low0 A B+branchFlowCharge G .low1 A B+
      branchFlowCharge G .high0 A B+branchFlowCharge G .high1 A B ≤
      atomicFamilyCarrier n G.support.length*atomicFlowBudget n G.support.length := by
  have h0 := branch_flow_charge_le G .low0 A B
  have h1 := branch_flow_charge_le G .low1 A B
  have h2 := branch_flow_charge_le G .high0 A B
  have h3 := branch_flow_charge_le G .high1 A B
  have ha := Nat.mul_le_mul_right (atomicFlowBudget n G.support.length)
    (total_atomic_count_polynomial G)
  have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3
  have hs' : branchFlowCharge G .low0 A B+branchFlowCharge G .low1 A B+
      branchFlowCharge G .high0 A B+branchFlowCharge G .high1 A B ≤
      ((branchAtoms G .low0).length+(branchAtoms G .low1).length+
        (branchAtoms G .high0).length+(branchAtoms G .high1).length)*atomicFlowBudget n G.support.length := by
    simpa only [Nat.add_mul] using hs
  exact Nat.le_trans hs' ha

end Paper2
