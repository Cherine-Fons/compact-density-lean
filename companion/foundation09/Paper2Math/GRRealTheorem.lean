import Paper2Math.GRRealCut

/-! Full Goemans--Ramakrishnan cut specialization with arbitrary real capacities.
The displayed cut-call bound counts actual calls to the supplied ordinary
least-source-cut primitive after inconsistent forced pairs have been discarded.
-/
noncomputable section
namespace Paper2Math.GRReal
open Paper2 Paper2.GR

def ordinaryCutOracle (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (I O : List (Fin n)) (a b : Fin n) :
    Option (Shore n) × Nat := forcedCutSolver engine es (a :: I) (b :: O)

theorem ordinary_cut_oracle_spec (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (I O : List (Fin n)) :
    OrdinaryOracleSpec (ForcedFamily I O) (capacity es)
      (fun a b => (ordinaryCutOracle engine es I O a b).1) := by
  intro a b
  rw [forced_pair_family_eq]
  exact ⟨forced_cut_solver_none_iff engine es (a :: I) (b :: O),
    forced_cut_solver_correct engine es (a :: I) (b :: O)⟩

def parityCutSolver (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (T : Shore n) (odd : Bool) (I O : List (Fin n)) :
    Option (Shore n) × Nat :=
  countedParityOracle (capacity es) (ordinaryCutOracle engine es I O)
    (terminalParity T) odd

/-- The full forced-family theorem is valid for both parity requests, arbitrary
real edge capacities, zero capacities, parallel records, loops, and all ties. -/
theorem real_parity_cut_certificate (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (s t : Fin n) (hi : s ∈ I) (ho : t ∈ O) :
    (parityCutSolver engine es T odd I O).2 ≤ n * n ∧
    ((parityCutSolver engine es T odd I O).1 = none ↔
      ¬ ∃ U, AtomicFamily T odd I O U) ∧
    (∀ S, (parityCutSolver engine es T odd I O).1 = some S →
      AtomicFamily T odd I O S ∧ ∀ X, AtomicFamily T odd I O X →
        capacity es S ≤ capacity es X) := by
  have hsep : ∀ U, ForcedFamily I O U →
      (∃ a, U a = true) ∧ (∃ b, U b = false) :=
    fun U hU => ⟨⟨s, hU.1 s hi⟩, ⟨t, hU.2 t ho⟩⟩
  have h := real_parity_oracle_reduction (forced_family_lattice I O)
    (cut_objective_submodular es _) (terminal_parity_modular T)
    (ordinaryCutOracle engine es I O) (ordinary_cut_oracle_spec engine es I O)
    (fun a b => forced_cut_solver_calls engine es (a :: I) (b :: O)) odd hsep
  refine ⟨h.1, ?_, ?_⟩
  · simpa only [parityCutSolver, atomic_family_iff_forced_parity] using h.2.1
  · intro S hS
    have hs := h.2.2 S hS
    refine ⟨(atomic_family_iff_forced_parity T odd I O S).mpr ⟨hs.1, hs.2.1⟩, ?_⟩
    intro X hX
    have hx := (atomic_family_iff_forced_parity T odd I O X).mp hX
    exact hs.2.2 X hx.1 hx.2

/-- Literal printed specialization: an even terminal set and forced source/sink.
The stronger theorem above shows that evenness is not needed for the oriented
shore algorithm; it is retained here to match the paper's T-cut convention. -/
theorem goemans_ramakrishnan_real_capacity (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (T : Shore n) (s t : Fin n)
    (_hEven : terminalCount T (top n) % 2 = 0) :
    (parityCutSolver engine es T true [s] [t]).2 ≤ n * n ∧
    ((parityCutSolver engine es T true [s] [t]).1 = none ↔
      ¬ ∃ U, AtomicFamily T true [s] [t] U) ∧
    (∀ S, (parityCutSolver engine es T true [s] [t]).1 = some S →
      AtomicFamily T true [s] [t] S ∧ ∀ X, AtomicFamily T true [s] [t] X →
        capacity es S ≤ capacity es X) := by
  exact real_parity_cut_certificate engine es T true [s] [t] s t (by simp) (by simp)

/-- Feasible instances return a minimum using at most n squared ordinary cuts;
there is no existence-of-an-optimum, separating-pair, or tie premise. -/
theorem feasible_real_T_cut_solved (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (T : Shore n) (s t : Fin n)
    (hEven : terminalCount T (top n) % 2 = 0)
    (hne : ∃ U, AtomicFamily T true [s] [t] U) :
    ∃ S, (parityCutSolver engine es T true [s] [t]).1 = some S ∧
      (parityCutSolver engine es T true [s] [t]).2 ≤ n * n ∧
      AtomicFamily T true [s] [t] S ∧ ∀ X, AtomicFamily T true [s] [t] X →
        capacity es S ≤ capacity es X := by
  have h := goemans_ramakrishnan_real_capacity engine es T s t hEven
  cases hr : (parityCutSolver engine es T true [s] [t]).1 with
  | none => exact False.elim ((h.2.1.mp hr) hne)
  | some S => exact ⟨S, rfl, h.1, h.2.2 S hr⟩

/-- The ordinary engine premise is inhabited by proved finite least-cut
existence, independently of all parity reduction theorems. -/
theorem real_T_cut_reduction_has_ordinary_engine : Nonempty LeastCutEngine :=
  ⟨existenceCutEngine⟩

end Paper2Math.GRReal
