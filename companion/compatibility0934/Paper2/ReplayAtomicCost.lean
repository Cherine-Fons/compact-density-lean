import Paper2.ReplayCutRecoveryCost
import Paper2.ReplayEligibilityCost

/-! The full guarded atomic calculation of Algorithm 1. The selected encoded
cut is scored before lifting, and its recovered integer travels with the shore. -/
namespace Paper2.AtomicReplay
open OracleRAM

def atomicResultCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) : Option (CountedShore n × Int) × Nat :=
  let guard := eligibleCounted G j F
  if guard.1 then
    let edges := atomicNetworkCounted G j A B F
    let encoded := encodedRun G j F edges.1
    match encoded.1 with
    | none => (none,guard.2+edges.2+encoded.2+5)
    | some X =>
      let recovered := recoverCounted G j A B F edges.1 X
      (some recovered.1,guard.2+edges.2+encoded.2+recovered.2+6)
  else (none,guard.2+2)

theorem atomic_result_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j) :
    (atomicResultCounted G j A B F).1.map (fun p => (shoreValue p.1,p.2)) =
      atomicResult G j A B F := by
  simp only [atomicResultCounted,atomicResult,eligible_counted_value G j F hF,
    atomic_network_counted_value]
  split
  · rw [← encoded_run_value G j A B F hF]
    cases hX : (encodedRun G j F (encodedAtomicNetwork G j A B F)).1 with
    | none => rfl
    | some X => exact congrArg some (recover_counted_value G j A B F X)
  · rfl

theorem atomic_result_counted_lookup {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j)
    (U : CountedShore n) (k : Int) (hU : (atomicResultCounted G j A B F).1 = some (U,k)) :
    ∀ v, (U v).2 ≤ 100*(n+4) := by
  dsimp only [atomicResultCounted] at hU
  split at hU
  · split at hU
    · cases hU
    · rename_i X hX
      cases hU
      have hx := encoded_run_lookup G j F _ X hX
      have hforce := branch_atom_terminal_and_forcing_bounds G j F hF
      have hn := contract_enumeration_size F.inside F.outside
      intro v
      have h := lifted_shore_counted_bound F.inside F.outside
        (contractEnumeration F.inside F.outside) X _ hx v
      change (liftedShoreCounted F.inside F.outside (contractEnumeration F.inside F.outside) X v).2 ≤ _
      unfold ordinaryQueryBudget at h
      omega
  · cases hU

private theorem per_descriptor_budget (n m : Nat) :
    n*(8*m+80)+60 + atomicTotalBudget n m + (m+n)*(2*ordinaryQueryBudget (n+2) 4+8)+
      n*(8*m+15)+2*n+14+6 ≤ 1000000*(n+4)^3*(m+n+4)^2 := by
  have hb := branch_specific_budget_polynomial n m 1
  have hnon : atomicTotalBudget n m ≤ branchSpecificBudget n m 1 := by
    unfold branchSpecificBudget
    omega
  have headroom : n*(8*m+80)+60 + (m+n)*(2*ordinaryQueryBudget (n+2) 4+8)+
      n*(8*m+15)+2*n+14+6 ≤ 800000*(n+4)^3*(m+n+4)^2 := by
    unfold ordinaryQueryBudget
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    grind
  grind

theorem atomic_result_counted_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j) :
    (atomicResultCounted G j A B F).2 ≤ 1000000*(n+4)^3*(G.support.length+n+4)^2 := by
  have hg := eligible_counted_local G j F hF
  have hb := per_descriptor_budget n G.support.length
  dsimp only [atomicResultCounted]
  split
  · rename_i hg'
    have hd := ((eligible_iff F).mp ((eligible_counted_value G j F hF).symm.trans hg')).1
    have hc := encoded_run_with_network_operations G j A B F hF hd
    dsimp only at hc
    split
    · omega
    · rename_i X hX
      have hx := encoded_run_lookup G j F _ X hX
      have hr := recover_counted_operations G j A B F X hx
      rw [atomic_network_counted_value] at hc ⊢
      omega
  · omega

end Paper2.AtomicReplay
