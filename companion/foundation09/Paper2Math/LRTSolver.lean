import Paper2Math.LRTNormalization
import Paper2Math.GomoryHuLRTBridge
import Paper2.ExecutableResidualOracle

/-!
Complete exact integer LRT blossom solver: actual Gomory--Hu construction,
the already verified ordinary flow engine, the local parity-flip scan, and
reconstruction of the original two-cost blossom. No cut-tree or blossom
oracle hypothesis remains in these public correctness theorems.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math.LRT
open Paper2

def baseEdges {n : Nat} {E : Type} [Fintype E] (D : ReducedInstance (Fin n) E) :
    List (Cut.Edge (Fin n)) :=
  D.order.items.map (fun e => ⟨D.left e, D.right e, D.weight e⟩)

theorem base_edges_capacity {n : Nat} {E : Type} [Fintype E]
    (D : ReducedInstance (Fin n) E) (U : Shore n) :
    Cut.capacity (baseEdges D) U = baseCost D U := by
  simp [Cut.capacity, baseEdges, baseCost, List.map_map, Cut.edgeValue, Cut.crosses, crossing,
    Function.comp_def]

theorem base_edges_length {n : Nat} {E : Type} [Fintype E] (D : ReducedInstance (Fin n) E) :
    (baseEdges D).length = Fintype.card E := by simp [baseEdges]

def actualBasis {n : Nat} {E : Type} [Fintype E] (root : Fin n)
    (D : ReducedInstance (Fin n) E) :=
  GomoryHu.fullCutBasis executableCutEngine root (baseEdges D)

theorem actual_basis_minimum {n : Nat} {E : Type} [Fintype E]
    (root : Fin n) (D : ReducedInstance (Fin n) E) : BasisMinimum D (actualBasis root D) := by
  intro i U hU
  have h := GomoryHu.full_cut_basis_minimum executableCutEngine root (baseEdges D) i U hU
  simpa only [base_edges_capacity, actualBasis] using h

def fullReducedSolve {n : Nat} {E : Type} [Fintype E] (root : Fin n)
    (D : ReducedInstance (Fin n) E) : Option (Shore n × Finset E) :=
  solveBlossom D (actualBasis root D)

theorem full_reduced_solver_correct {n : Nat} {E : Type} [Fintype E]
    (root : Fin n) (D : ReducedInstance (Fin n) E) (heven : (∑ v, D.terminal v) = 0)
    (p : Shore n × Finset E) (hp : fullReducedSolve root D = some p) :
    Blossom D p.1 p.2 ∧ ∀ U F, Blossom D U F → blossomCost D p.1 p.2 ≤ blossomCost D U F :=
  blossom_solver_correct D (actualBasis root D) heven (actual_basis_minimum root D) p hp

theorem full_reduced_solver_none_iff {n : Nat} {E : Type} [Fintype E]
    (root : Fin n) (D : ReducedInstance (Fin n) E) (heven : (∑ v, D.terminal v) = 0) :
    fullReducedSolve root D = none ↔ ¬∃ U F, Blossom D U F :=
  blossom_solver_none_iff D (actualBasis root D) heven (actual_basis_minimum root D)

theorem full_reduced_root_out {n : Nat} {E : Type} [Fintype E]
    (root : Fin n) (D : ReducedInstance (Fin n) E)
    (p : Shore n × Finset E) (hp : fullReducedSolve root D = some p) : p.1 root = false := by
  obtain ⟨i,_,hi⟩ := (scan_candidate_iff D (actualBasis root D) p).mp
    (GR.integer_argmin_mem _ _ p hp)
  rw [← hi]
  exact Bool.xor_self _

def fullOriginalSolve {n : Nat} {E : Type} [Fintype E] [DecidableEq E]
    (root : Fin n) (D : OriginalInstance (Fin n) E) : Option (Shore n × Finset E) :=
  (fullReducedSolve root (reduced D)).map (fun p => (p.1, switchFlips D p.1 p.2))

theorem full_original_solver_correct {n : Nat} {E : Type} [Fintype E] [DecidableEq E]
    (root : Fin n) (D : OriginalInstance (Fin n) E) (heven : (∑ v, D.terminal v) = 0)
    (p : Shore n × Finset E) (hp : fullOriginalSolve root D = some p) :
    p.1 root = false ∧ OriginalBlossom D p.1 p.2 ∧
      ∀ U F, OriginalBlossom D U F → originalCost D p.1 p.2 ≤ originalCost D U F := by
  obtain ⟨a, ha, hpa⟩ := Option.map_eq_some_iff.mp hp
  subst p
  have hc := full_reduced_solver_correct root (reduced D) (reduced_terminal_even D heven) a ha
  have hr := original_blossom_of_reduced D a.1 a.2 hc.1
  refine ⟨full_reduced_root_out root (reduced D) a ha, hr.1, ?_⟩
  intro U F hF
  rw [hr.2, original_cost_switch D U F hF.1]
  exact hc.2 U _ ((switched_blossom_iff D U F).mp hF)

theorem full_original_solver_none_iff {n : Nat} {E : Type} [Fintype E] [DecidableEq E]
    (root : Fin n) (D : OriginalInstance (Fin n) E) (heven : (∑ v, D.terminal v) = 0) :
    fullOriginalSolve root D = none ↔ ¬∃ U F, OriginalBlossom D U F := by
  rw [fullOriginalSolve, Option.map_eq_none_iff,
    full_reduced_solver_none_iff root (reduced D) (reduced_terminal_even D heven)]
  constructor
  · intro hn ⟨U,F,hF⟩
    exact hn ⟨U, switchFlips D U F, (switched_blossom_iff D U F).mp hF⟩
  · intro hn ⟨U,F,hF⟩
    exact hn ⟨U, switchFlips D U F, (original_blossom_of_reduced D U F hF).1⟩

/-- The exact flow count for the same cut-tree used by the implemented scan. -/
theorem lrt_ordinary_flow_count {n : Nat} {E : Type} [Fintype E]
    (root : Fin n) (D : ReducedInstance (Fin n) E) :
    (GomoryHu.fullTree executableCutEngine root (baseEdges D)).calls = n - 1 ∧
      (scanCandidates D (actualBasis root D)).length ≤ n - 1 := by
  refine ⟨GomoryHu.full_tree_call_count _ _ _, ?_⟩
  have h := scan_candidates_length D (actualBasis root D)
  simpa only [Fintype.card_fin, GomoryHu.full_tree_edge_count] using h

end Paper2Math.LRT
