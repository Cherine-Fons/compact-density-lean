import Paper2Math.LRTSolver
import Mathlib.Logic.Equiv.Fin.Basic

/-! Relabel the actual LRT solver by a fixed vertex equivalence. This is a
linear relabeling of edge endpoints, not a new optimization oracle. -/
noncomputable section
open scoped BigOperators
namespace Paper2Math.LRT

variable {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
  [DecidableEq V] [DecidableEq W] [DecidableEq E]

def transportOriginal (e : V ≃ W) (D : OriginalInstance V E) : OriginalInstance W E where
  order := D.order
  left i := e (D.left i)
  right i := e (D.right i)
  cost0 := D.cost0
  cost1 := D.cost1
  allowed := D.allowed
  terminal w := D.terminal (e.symm w)

omit [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E] in
theorem transport_terminal_even (e : V ≃ W) (D : OriginalInstance V E)
    (he : (∑ v, D.terminal v) = 0) :
    (∑ w, (transportOriginal e D).terminal w) = 0 := by
  simpa only [transportOriginal, e.symm.sum_comp] using he

omit [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E] in
theorem transport_parity (e : V ≃ W) (D : OriginalInstance V E) (U : W → Bool) :
    linearParity (transportOriginal e D).terminal U = linearParity D.terminal (U ∘ e) := by
  unfold linearParity transportOriginal
  simpa only [Equiv.symm_apply_apply, Function.comp_def] using
    (e.sum_comp (fun w => D.terminal (e.symm w) * bit (U w))).symm

omit [DecidableEq E] in
theorem transport_blossom (e : V ≃ W) (D : OriginalInstance V E)
    (U : W → Bool) (F : Finset E) :
    OriginalBlossom (transportOriginal e D) U F ↔ OriginalBlossom D (U ∘ e) F := by
  simp only [OriginalBlossom, transport_parity]
  rfl

omit [Fintype V] [Fintype W] in
theorem transport_cost (e : V ≃ W) (D : OriginalInstance V E)
    (U : W → Bool) (F : Finset E) :
    originalCost (transportOriginal e D) U F = originalCost D (U ∘ e) F := rfl

def relabeledSolve {n : Nat} (e : V ≃ Fin n) (root : V)
    (D : OriginalInstance V E) : Option ((V → Bool) × Finset E) :=
  (fullOriginalSolve (e root) (transportOriginal e D)).map (fun p => (p.1 ∘ e, p.2))

theorem relabeled_solver_correct {n : Nat} (e : V ≃ Fin n) (root : V)
    (D : OriginalInstance V E) (heven : (∑ v, D.terminal v) = 0)
    (p : (V → Bool) × Finset E) (hp : relabeledSolve e root D = some p) :
    p.1 root = false ∧ OriginalBlossom D p.1 p.2 ∧
      ∀ U F, OriginalBlossom D U F → originalCost D p.1 p.2 ≤ originalCost D U F := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hp
  have hc := full_original_solver_correct (e root) (transportOriginal e D)
    (transport_terminal_even e D heven) a ha
  refine ⟨hc.1, (transport_blossom e D a.1 a.2).mp hc.2.1, ?_⟩
  intro U F hF
  have hb : OriginalBlossom (transportOriginal e D) (U ∘ e.symm) F := by
    apply (transport_blossom e D _ F).mpr
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hF
  have hm := hc.2.2 _ F hb
  simpa only [transport_cost, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id] using hm

theorem relabeled_solver_none_iff {n : Nat} (e : V ≃ Fin n) (root : V)
    (D : OriginalInstance V E) (heven : (∑ v, D.terminal v) = 0) :
    relabeledSolve e root D = none ↔ ¬∃ U F, OriginalBlossom D U F := by
  rw [relabeledSolve, Option.map_eq_none_iff,
    full_original_solver_none_iff (e root) (transportOriginal e D)
      (transport_terminal_even e D heven)]
  constructor
  · rintro hn ⟨U,F,hF⟩
    apply hn
    refine ⟨U ∘ e.symm,F,(transport_blossom e D _ _).mpr ?_⟩
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hF
  · rintro hn ⟨U,F,hF⟩
    exact hn ⟨U ∘ e,F,(transport_blossom e D U F).mp hF⟩

end Paper2Math.LRT
