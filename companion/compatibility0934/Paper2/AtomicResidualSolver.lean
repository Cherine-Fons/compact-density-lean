import Paper2.ParityCutSolver
import Paper2.BranchResidualAggregation

/-! Composition of sign routing, forced contraction, parity anchoring, all-pairs
parity cuts, and exact branch aggregation. The least-cut engine remains explicit. -/
namespace Paper2

def encodedAtomicNetwork {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    List (Cut.Edge (Fin (contractEnumeration F.inside F.outside).vertices.length)) :=
  (atomicResidualNetwork G j A B F).map
    (Cut.mapEdge (contractEnumeration F.inside F.outside).encode)

def encodedAtomicTerminals {n : Nat} (F : AtomicDescriptor n) :
    Shore (contractEnumeration F.inside F.outside).vertices.length :=
  (contractEnumeration F.inside F.outside).encodeShore
    (atomicCutTerminals F.terminals F.odd F.inside F.outside)

def encodedAtomicFeasible {n : Nat} (F : AtomicDescriptor n)
    (X : Shore (contractEnumeration F.inside F.outside).vertices.length) : Prop :=
  AtomicFamily (encodedAtomicTerminals F) true
    [(contractEnumeration F.inside F.outside).encode .source]
    [(contractEnumeration F.inside F.outside).encode .sink] X

theorem encoded_atomic_feasible_iff {n : Nat} (F : AtomicDescriptor n)
    (X : Shore (contractEnumeration F.inside F.outside).vertices.length) :
    encodedAtomicFeasible F X ↔
      AtomicCutFeasible F ((contractEnumeration F.inside F.outside).decodeShore X) := by
  let E := contractEnumeration F.inside F.outside
  have hc := E.encoded_terminal_count
    (atomicCutTerminals F.terminals F.odd F.inside F.outside) (E.decodeShore X)
  rw [VertexEnumeration.encode_decode_shore] at hc
  change terminalCount (encodedAtomicTerminals F) X =
    contractTerminalCount (atomicCutTerminals F.terminals F.odd F.inside F.outside)
      (E.decodeShore X) at hc
  simp only [encodedAtomicFeasible,AtomicFamily,List.mem_singleton,forall_eq,
    AtomicCutFeasible,ContractSourceShore,VertexEnumeration.decodeShore,ite_true,hc]
  exact and_assoc.symm

theorem encoded_atomic_cut_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n)
    (X : Shore (contractEnumeration F.inside F.outside).vertices.length) :
    Cut.capacity (encodedAtomicNetwork G j A B F) X =
      Cut.capacity (atomicResidualNetwork G j A B F)
        ((contractEnumeration F.inside F.outside).decodeShore X) := by
  rw [encodedAtomicNetwork,Cut.capacity_map]
  rfl

def atomicParitySolve (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n) :=
  let E := contractEnumeration F.inside F.outside
  parityCutSolver engine (encodedAtomicNetwork G j A B F) (encodedAtomicTerminals F)
    true [E.encode .source] [E.encode .sink]

def atomicResidualSolve (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n) : Option (Shore n) :=
  if ForcedDisjoint F.inside F.outside then
    (atomicParitySolve engine G j A B F).map (fun X =>
      liftShore F.inside F.outside ((contractEnumeration F.inside F.outside).decodeShore X))
  else none

theorem atomic_parity_solve_none_iff (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    atomicParitySolve engine G j A B F = none ↔ ¬ ∃ X, encodedAtomicFeasible F X :=
  parity_cut_solver_none_iff engine _ _ _ _ _
    ((contractEnumeration F.inside F.outside).encode .source)
    ((contractEnumeration F.inside F.outside).encode .sink) (by simp) (by simp)

theorem atomic_parity_solve_correct (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n)
    (X : Shore (contractEnumeration F.inside F.outside).vertices.length)
    (hX : atomicParitySolve engine G j A B F = some X) :
    encodedAtomicFeasible F X ∧ ∀ Y, encodedAtomicFeasible F Y →
      Cut.capacity (encodedAtomicNetwork G j A B F) X ≤
        Cut.capacity (encodedAtomicNetwork G j A B F) Y :=
  parity_cut_solver_correct engine _ _ _ _ _
    ((contractEnumeration F.inside F.outside).encode .source)
    ((contractEnumeration F.inside F.outside).encode .sink) (by simp) (by simp) X hX

theorem atomic_residual_solve_none_iff (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    atomicResidualSolve engine G j A B F = none ↔ ¬ ∃ U, F.Accepts U := by
  by_cases hd : ForcedDisjoint F.inside F.outside
  · simp only [atomicResidualSolve,hd,ite_true,Option.map_eq_none_iff,
      atomic_parity_solve_none_iff]
    constructor
    · intro hn ⟨U,hU⟩
      let E := contractEnumeration F.inside F.outside
      refine hn ⟨E.encodeShore (descendShore F.inside F.outside U),?_⟩
      rw [encoded_atomic_feasible_iff,VertexEnumeration.decode_encode_shore]
      exact atomic_source_cut_descends F U hU
    · intro hn ⟨X,hX⟩
      exact hn ⟨_,atomic_source_cut_lifts F hd _ ((encoded_atomic_feasible_iff F X).mp hX)⟩
  · simp only [atomicResidualSolve,hd,ite_false,true_iff]
    intro ⟨U,hU⟩
    apply hd
    intro v hi ho
    have := hU.1 v hi
    have := hU.2.1 v ho
    grind

theorem atomic_residual_solve_correct (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) (F : AtomicDescriptor n) (U : Shore n)
    (hU : atomicResidualSolve engine G j A B F = some U) :
    F.Accepts U ∧ ∀ W, F.Accepts W → clearedResidual G j A B U ≤ clearedResidual G j A B W := by
  unfold atomicResidualSolve at hU
  split at hU
  · rename_i hd
    obtain ⟨X,hX,rfl⟩ := Option.map_eq_some_iff.mp hU
    have hx := atomic_parity_solve_correct engine G j A B F X hX
    apply atomic_cut_minimum_gives_residual_minimum G j A B F hd _
      ((encoded_atomic_feasible_iff F X).mp hx.1)
    intro Y hY
    let E := contractEnumeration F.inside F.outside
    have hy : encodedAtomicFeasible F (E.encodeShore Y) := by
      rw [encoded_atomic_feasible_iff,VertexEnumeration.decode_encode_shore]
      exact hY
    have hm := hx.2 (E.encodeShore Y) hy
    simpa only [encoded_atomic_cut_value,E,VertexEnumeration.decode_encode_shore] using hm
  · simp at hU

theorem atomic_residual_solver_spec (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) :
    AtomicResidualSolverSpec (clearedResidual G j A B) (atomicResidualSolve engine G j A B) :=
  ⟨atomic_residual_solve_none_iff engine G j A B,atomic_residual_solve_correct engine G j A B⟩

def branchResidualSolve (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (A : Int) (B : Nat) : Option (Shore n) :=
  aggregateBranchResidual G j A B (atomicResidualSolve engine G j A B)

theorem branch_residual_solve_none_iff (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) :
    branchResidualSolve engine G j A B = none ↔ ¬ ∃ U, BranchDomain G j U :=
  aggregate_branch_residual_none_iff G ha j A B _ (atomic_residual_solver_spec engine G j A B)

theorem branch_residual_solve_correct (engine : LeastCutEngine) {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (A : Int) (B : Nat) (U : Shore n)
    (hU : branchResidualSolve engine G j A B = some U) :
    BranchDomain G j U ∧ ∀ W, BranchDomain G j W →
      clearedResidual G j A B U ≤ clearedResidual G j A B W :=
  aggregate_branch_residual_correct G ha j A B _ (atomic_residual_solver_spec engine G j A B) U hU

end Paper2
