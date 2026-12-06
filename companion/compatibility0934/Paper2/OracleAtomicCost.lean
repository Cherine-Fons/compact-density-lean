import Paper2.OracleAtomicConstructionCost

namespace Paper2
namespace OracleRAM

theorem ordinary_total_budget_mono {n N m M L H : Nat}
    (hn : n ≤ N) (hm : m ≤ M) (hL : L ≤ H) :
    ordinaryTotalBudget n m L ≤ ordinaryTotalBudget N M H := by
  have hf := ordinary_flow_budget_mono hn hm
  have ha : n+m+1 ≤ N+M+1 := by omega
  have hb : L+n+3 ≤ H+N+3 := by omega
  exact Nat.add_le_add hf (Nat.mul_le_mul (Nat.mul_le_mul_left 200 ha) hb)

theorem parity_total_budget_mono {n N m M L H K J : Nat}
    (hn : n ≤ N) (hm : m ≤ M) (hL : L ≤ H) (hK : K ≤ J) :
    parityTotalBudget n m L K ≤ parityTotalBudget N M H J := by
  have hD : ordinaryQueryBudget n (L+2) ≤ ordinaryQueryBudget N (H+2) := by
    unfold ordinaryQueryBudget; omega
  have ho := ordinary_total_budget_mono hn hm (show L+2 ≤ H+2 by omega)
  have ht := Nat.mul_le_mul hn (show K+ordinaryQueryBudget n (L+2)+8 ≤
    J+ordinaryQueryBudget N (H+2)+8 by omega)
  have he := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm)
    (show 2*ordinaryQueryBudget n (L+2)+8 ≤ 2*ordinaryQueryBudget N (H+2)+8 by omega)
  have hs := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ho ht) he) 40
  have hmain := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hs
  exact Nat.add_le_add_right (Nat.add_le_add hmain (Nat.mul_le_mul_left 4 hn)) 20

def atomicResidualCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) : Option (CountedShore n) × Nat :=
  let decision := disjointCounted F.inside F.outside (List.finRange n)
  let checkCost := decision.2+2*n+4
  if decision.1 then
    let E := contractEnumeration F.inside F.outside
    let edges := atomicNetworkCounted G j A B F
    let terminals := encodedAtomicTerminalsCounted G j F
    let result := parityCutCounted edges.1 terminals.1 true [E.encode .source] [E.encode .sink]
    (result.1.map (liftedShoreCounted F.inside F.outside E),
      checkCost+edges.2+terminals.2+result.2+2*enumerationCharge F.inside F.outside+
      (indexCounted (.source : ContractVertex F.inside F.outside) E.vertices).2+
      (indexCounted (.sink : ContractVertex F.inside F.outside) E.vertices).2+10)
  else (none, checkCost)

theorem atomic_residual_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j) :
    (atomicResidualCounted G j A B F).1.map shoreValue =
      atomicResidualSolve executableCutEngine G j A B F := by
  unfold atomicResidualCounted atomicResidualSolve
  simp only [disjoint_counted_finrange]
  split
  · simp only [atomic_network_counted_value, Option.map_map]
    have hl : (shoreValue ∘ liftedShoreCounted F.inside F.outside (contractEnumeration F.inside F.outside)) =
        (fun U => liftShore F.inside F.outside
          ((contractEnumeration F.inside F.outside).decodeShore (shoreValue U))) := by
      funext U
      exact lifted_shore_counted_value _ _ _ U
    rw [hl]
    change Option.map ((fun X => liftShore F.inside F.outside
      ((contractEnumeration F.inside F.outside).decodeShore X)) ∘ shoreValue) _ = _
    rw [← Option.map_map, parity_cut_counted_value,
      encoded_atomic_terminals_counted_value G j F hF]
    rfl
  · rfl

theorem atomic_residual_counted_lookup {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j)
    (U : CountedShore n) (hU : (atomicResidualCounted G j A B F).1 = some U) :
    ∀ v, (U v).2 ≤ 100*(n+4) := by
  have hforce := branch_atom_terminal_and_forcing_bounds G j F hF
  have hn := contract_enumeration_size F.inside F.outside
  unfold atomicResidualCounted at hU
  simp only [disjoint_counted_finrange] at hU
  split at hU
  · obtain ⟨X,hX,rfl⟩ := Option.map_eq_some_iff.mp hU
    have hq := parity_cut_counted_lookup _ _ _ _ _ X hX
    intro v
    have hl := lifted_shore_counted_bound F.inside F.outside
      (contractEnumeration F.inside F.outside) X _ hq v
    simp only [List.length_cons, List.length_nil] at hl
    unfold ordinaryQueryBudget at hl
    omega
  · simp at hU

def atomicTotalBudget (n m : Nat) : Nat :=
  atomicConstructionBudget n m 4+terminalConstructionBudget n m+
    parityTotalBudget (n+2) (m+n) 2 (terminalQueryBudget n m)+100*(n+2)

theorem atomic_residual_counted_charge {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j) :
    (atomicResidualCounted G j A B F).2 ≤ atomicTotalBudget n G.support.length := by
  have hforce := branch_atom_terminal_and_forcing_bounds G j F hF
  have hL : F.inside.length+F.outside.length ≤ 4 := by omega
  have hn := contract_enumeration_size F.inside F.outside
  have hd := disjoint_counted_bound F.inside F.outside (List.finRange n)
  simp only [List.length_finRange] at hd
  have he := enumeration_charge_bound F.inside F.outside
  have hnet := atomic_network_counted_charge G j A B F
  have ht := encoded_atomic_terminals_counted_construction_bound G j F hF
  have hp := parity_cut_counted_charge (atomicNetworkCounted G j A B F).1
    (encodedAtomicTerminalsCounted G j F).1 true
    [(contractEnumeration F.inside F.outside).encode .source]
    [(contractEnumeration F.inside F.outside).encode .sink]
    (terminalQueryBudget n G.support.length) (encoded_atomic_terminals_counted_query_bound G j F)
  rw [atomic_network_counted_value, encoded_atomic_edge_count] at hp
  simp only [List.length_cons, List.length_nil] at hp
  have hp' := parity_total_budget_mono hn (Nat.le_refl (G.support.length+n))
    (show 0+1+(0+1) ≤ 2 by decide) (Nat.le_refl (terminalQueryBudget n G.support.length))
  have hs := index_counted_bound (.source : ContractVertex F.inside F.outside)
    (contractEnumeration F.inside F.outside).vertices
  have hsnk := index_counted_bound (.sink : ContractVertex F.inside F.outside)
    (contractEnumeration F.inside F.outside).vertices
  have hprod := Nat.mul_le_mul_left (G.support.length+n)
    (show 6*(F.inside.length+F.outside.length+n+2)+23 ≤ 6*(4+n+2)+23 by omega)
  have hprod' := Nat.mul_le_mul_left n (show 3*(F.inside.length+F.outside.length)+12 ≤ 3*4+12 by omega)
  have hcheck := Nat.mul_le_mul_left n (show 3*(F.inside.length+F.outside.length)+8 ≤ 20 by omega)
  dsimp only [atomicResidualCounted]
  split
  · rw [atomic_network_counted_value]
    unfold atomicTotalBudget atomicConstructionBudget at *
    omega
  · unfold atomicTotalBudget
    omega

end OracleRAM
end Paper2
