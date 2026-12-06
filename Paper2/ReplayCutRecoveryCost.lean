import Paper2.AtomicReplayCertificate
import Paper2.BranchSpecificOperationBound
import Paper2.OracleIntegerBounds

/-! Recovery of the cleared score from the selected encoded cut, with
charges for cut memberships, the independent shift, and integer arithmetic. -/
namespace Paper2.AtomicReplay
open OracleRAM

def negativeShiftScan {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) : List (Fin n) → Nat × Nat
  | [] => (0,1)
  | v :: vs =>
    let c := coefficientCounted G j A B v
    let tail := negativeShiftScan G j A B vs
    ((if c.1 < 0 then c.1.natAbs else 0)+tail.1,c.2+tail.2+6)

theorem negative_shift_scan_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (vs : List (Fin n)) :
    (negativeShiftScan G j A B vs).1 = (vs.map (fun v =>
      if clearedResidualCoefficient G j A B v < 0 then
        (clearedResidualCoefficient G j A B v).natAbs else 0)).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [negativeShiftScan,coefficient_counted_value,ih,List.map_cons,List.sum_cons]

theorem negative_shift_scan_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (vs : List (Fin n)) :
    (negativeShiftScan G j A B vs).2 = vs.length*(8*G.support.length+15)+1 := by
  induction vs with
  | nil => simp [negativeShiftScan]
  | cons v vs ih =>
    simp only [negativeShiftScan,coefficient_counted_operations,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The parity optimizer's measured shore is used before contraction is
undone. The iteration over the n shift terms includes construction of finRange;
the additive charge includes the branch constant, signed operations and return. -/
def recoverCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch) (A : Int) (B : Nat)
    (F : AtomicDescriptor n)
    (edges : List (Cut.Edge (Fin (contractEnumeration F.inside F.outside).vertices.length)))
    (X : CountedShore (contractEnumeration F.inside F.outside).vertices.length) :
    (CountedShore n × Int) × Nat :=
  let cut := cutScoreCounted edges X
  let shift := negativeShiftScan G j A B (List.finRange n)
  let score := cut.1 - (shift.1 : Int) + clearedResidualConstant j A B
  ((liftedShoreCounted F.inside F.outside (contractEnumeration F.inside F.outside) X,score),
    cut.2+shift.2+2*n+12)

theorem recover_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n)
    (X : CountedShore (contractEnumeration F.inside F.outside).vertices.length) :
    let r := recoverCounted G j A B F (encodedAtomicNetwork G j A B F) X
    (shoreValue r.1.1,r.1.2) = cutResult G j A B F (shoreValue X) := by
  dsimp only [recoverCounted,cutResult]
  rw [cut_score_counted_value,negative_shift_scan_value,lifted_shore_counted_value]
  rfl

theorem recover_counted_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n)
    (X : CountedShore (contractEnumeration F.inside F.outside).vertices.length)
    (hx : ∀ v, (X v).2 ≤ ordinaryQueryBudget (contractEnumeration F.inside F.outside).vertices.length 4) :
    (recoverCounted G j A B F (encodedAtomicNetwork G j A B F) X).2 ≤
      (G.support.length+n)*(2*ordinaryQueryBudget (n+2) 4+8)+
      n*(8*G.support.length+15)+2*n+14 := by
  have hn := contract_enumeration_size F.inside F.outside
  have hq : ordinaryQueryBudget (contractEnumeration F.inside F.outside).vertices.length 4 ≤
      ordinaryQueryBudget (n+2) 4 := by unfold ordinaryQueryBudget; omega
  have hc := cut_counted_bound X (encodedAtomicNetwork G j A B F) _ (fun v => Nat.le_trans (hx v) hq)
  rw [encoded_atomic_edge_count] at hc
  dsimp only [recoverCounted,cutScoreCounted]
  rw [negative_shift_scan_operations,List.length_finRange]
  omega

/-- Every subtotal in the recursive nonnegative shift sum is the sum over a
suffix of the vertex list. -/
theorem negative_shift_scan_intermediate {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (p : StoredParameter) (front tail : List (Fin n))
    (h : List.finRange n = front ++ tail) :
    (negativeShiftScan G j p.numerator p.denominator tail).1 ≤ oracleIntegerBudget G p := by
  have hs := (oracle_integer_budget_bounds G ha j p).2.1
  rw [negative_shift_scan_value]
  unfold clearedNegativeShift at hs
  rw [h,List.map_append,List.sum_append] at hs
  omega

/-- The actual cut score, independent shift, intermediate signed subtraction,
and stored residual have the same magnitude carrier as the existing bit proof.
This holds even before restricting the encoded shore to an optimal cut. -/
theorem recover_counted_integer_bounds {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (p : StoredParameter) (F : AtomicDescriptor n)
    (X : CountedShore (contractEnumeration F.inside F.outside).vertices.length) :
    let edges := encodedAtomicNetwork G j p.numerator p.denominator F
    let cut := (cutScoreCounted edges X).1
    let shift := (negativeShiftScan G j p.numerator p.denominator (List.finRange n)).1
    let K := oracleIntegerBudget G p
    cut.natAbs ≤ K ∧ shift ≤ K ∧ (cut-(shift : Int)).natAbs ≤ 2*K ∧
      (recoverCounted G j p.numerator p.denominator F edges X).1.2.natAbs ≤ 3*K := by
  dsimp only
  let edges := encodedAtomicNetwork G j p.numerator p.denominator F
  let cut := (cutScoreCounted edges X).1
  let shift := (negativeShiftScan G j p.numerator p.denominator (List.finRange n)).1
  let K := oracleIntegerBudget G p
  have bounds := oracle_integer_budget_bounds G ha j p
  have hmass := bounds.2.2.2.1 F
  rw [Cut.directed_image_capacity_sum] at hmass
  have hcut : cut.natAbs ≤ K := by
    have hc := Cut.cut_capacity_le_mass edges (shoreValue X)
    change (cutScoreCounted edges X).1.natAbs ≤ _
    rw [cut_score_counted_value]
    change Cut.capacity edges (shoreValue X) ≤ _
    change 2*Cut.capacityMass edges ≤ K at hmass
    omega
  have hs : shift ≤ K := negative_shift_scan_intermediate G ha j p [] (List.finRange n) rfl
  have sub := Int.natAbs_sub_le cut (shift : Int)
  simp only [Int.natAbs_natCast] at sub
  have hr := Int.natAbs_add_le (cut-(shift : Int)) (clearedResidualConstant j p.numerator p.denominator)
  have hconstant : (clearedResidualConstant j p.numerator p.denominator).natAbs ≤ K := bounds.2.2.1
  exact ⟨hcut,hs,show (cut-(shift : Int)).natAbs ≤ 2*K from by omega,show ((cut-(shift : Int))+clearedResidualConstant j p.numerator
    p.denominator).natAbs ≤ 3*K from by omega⟩

/-- Cost of the encoded parity run and its contracted source/sink indices.
The encoded network is passed in so the subsequent score evaluation reuses it. -/
def encodedRun {n : Nat} (G : CompactInstance n) (j : DensityBranch) (F : AtomicDescriptor n)
    (edges : List (Cut.Edge (Fin (contractEnumeration F.inside F.outside).vertices.length))) :
    Option (CountedShore (contractEnumeration F.inside F.outside).vertices.length) × Nat :=
  let E := contractEnumeration F.inside F.outside
  let terminals := encodedAtomicTerminalsCounted G j F
  let result := parityCutCounted edges terminals.1 true [E.encode .source] [E.encode .sink]
  (result.1,terminals.2+result.2+2*enumerationCharge F.inside F.outside+
    (indexCounted (.source : ContractVertex F.inside F.outside) E.vertices).2+
    (indexCounted (.sink : ContractVertex F.inside F.outside) E.vertices).2+10)

theorem encoded_run_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j) :
    (encodedRun G j F (encodedAtomicNetwork G j A B F)).1.map shoreValue =
      atomicParitySolve executableCutEngine G j A B F := by
  simp only [encodedRun,parity_cut_counted_value,encoded_atomic_terminals_counted_value G j F hF]
  rfl

theorem encoded_run_lookup {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (F : AtomicDescriptor n)
    (edges : List (Cut.Edge (Fin (contractEnumeration F.inside F.outside).vertices.length)))
    (X : CountedShore (contractEnumeration F.inside F.outside).vertices.length)
    (hX : (encodedRun G j F edges).1 = some X) :
    ∀ v, (X v).2 ≤ ordinaryQueryBudget (contractEnumeration F.inside F.outside).vertices.length 4 := by
  let E := contractEnumeration F.inside F.outside
  exact parity_cut_counted_lookup edges (encodedAtomicTerminalsCounted G j F).1 true
    [E.encode .source] [E.encode .sink] X hX

/-- The carried-over graph construction and encoded parity call are bounded
by the corresponding part of the previously measured concrete atomic run. -/
theorem encoded_run_with_network_operations {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j)
    (hd : ForcedDisjoint F.inside F.outside) :
    let edges := atomicNetworkCounted G j A B F
    edges.2 + (encodedRun G j F edges.1).2 ≤ atomicTotalBudget n G.support.length := by
  have h := atomic_residual_counted_charge G j A B F hF
  simp only [atomicResidualCounted,disjoint_counted_finrange,hd,ite_true] at h
  dsimp only [encodedRun]
  omega

end Paper2.AtomicReplay
