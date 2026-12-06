import Paper2.ForcedCutMinimization

/-! Executable ordinary-pair reduction and parity selection, parameterized by
a least-cut engine. This separates the proved reduction from the engine's
implementation and its independent operation-count contract. -/
namespace Paper2

structure LeastCutEngine where
  solve : {n : Nat} → List (Flow.Arc (Fin n)) → Fin n → Fin n → Shore n
  correct : ∀ {n : Nat} (arcs : List (Flow.Arc (Fin n))) (s t : Fin n), s ≠ t →
    Flow.LeastMinimumSourceCut arcs s t (solve arcs s t)

instance {n : Nat} (I O : List (Fin n)) : Decidable (ForcedDisjoint I O) := by
  unfold ForcedDisjoint
  infer_instance

def forcedCutSolver (engine : LeastCutEngine) {n : Nat}
    (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) : Option (Shore n) :=
  if ForcedDisjoint I O then
    let E := contractEnumeration I O
    let X := engine.solve (Cut.directedImage (encodedForcedCutEdges es I O))
      (E.encode .source) (E.encode .sink)
    some (liftShore I O (E.decodeShore X))
  else none

theorem forced_cut_solver_none_iff (engine : LeastCutEngine) {n : Nat}
    (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) :
    forcedCutSolver engine es I O = none ↔ ¬ ∃ U, GR.ForcedFamily I O U := by
  rw [forced_family_nonempty_iff]
  unfold forcedCutSolver
  split <;> simp_all

theorem forced_cut_solver_correct (engine : LeastCutEngine) {n : Nat}
    (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) (U : Shore n)
    (hU : forcedCutSolver engine es I O = some U) :
    GR.LeastMinimizer (GR.ForcedFamily I O) (GR.cutObjective es) U := by
  unfold forcedCutSolver at hU
  split at hU
  · rename_i hd
    cases hU
    exact least_cut_gives_forced_minimum es I O hd _
      (engine.correct _ _ _ (contracted_source_sink_distinct I O))
  · simp at hU

def ordinaryCutOracle (engine : LeastCutEngine) {n : Nat}
    (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) (a b : Fin n) : Option (Shore n) :=
  forcedCutSolver engine es (a::I) (b::O)

theorem forced_pair_family_eq {n : Nat} (I O : List (Fin n)) (a b : Fin n) :
    GR.ForcedPair (GR.ForcedFamily I O) a b = GR.ForcedFamily (a::I) (b::O) := by
  funext U
  apply propext
  simp [GR.ForcedPair,GR.ForcedFamily]
  grind

theorem ordinary_cut_oracle_spec (engine : LeastCutEngine) {n : Nat}
    (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) :
    GR.OrdinaryOracleSpec (GR.ForcedFamily I O) (GR.cutObjective es)
      (ordinaryCutOracle engine es I O) := by
  intro a b
  rw [forced_pair_family_eq]
  exact ⟨forced_cut_solver_none_iff engine es (a::I) (b::O),
    forced_cut_solver_correct engine es (a::I) (b::O)⟩

def parityCutSolver (engine : LeastCutEngine) {n : Nat}
    (es : List (Cut.Edge (Fin n))) (T : Shore n) (odd : Bool) (I O : List (Fin n)) :
    Option (Shore n) :=
  GR.parityOracle (GR.cutObjective es) (ordinaryCutOracle engine es I O) (GR.terminalParity T) odd

theorem parity_cut_solver_none_iff (engine : LeastCutEngine) {n : Nat}
    (es : List (Cut.Edge (Fin n))) (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (s t : Fin n) (hi : s ∈ I) (ho : t ∈ O) :
    parityCutSolver engine es T odd I O = none ↔ ¬ ∃ U, AtomicFamily T odd I O U := by
  have hsep : ∀ U, GR.ForcedFamily I O U →
      (∃ a, U a = true) ∧ (∃ b, U b = false) :=
    fun U hU => ⟨⟨s,hU.1 s hi⟩,⟨t,hU.2 t ho⟩⟩
  have h := GR.parity_oracle_none_iff (GR.forced_family_lattice I O)
    (GR.cut_objective_submodular es _) (GR.terminal_parity_modular T)
    (ordinary_cut_oracle_spec engine es I O) odd hsep
  simpa only [parityCutSolver,GR.atomic_family_iff_forced_parity] using h

theorem parity_cut_solver_correct (engine : LeastCutEngine) {n : Nat}
    (es : List (Cut.Edge (Fin n))) (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (s t : Fin n) (hi : s ∈ I) (ho : t ∈ O)
    (U : Shore n) (hU : parityCutSolver engine es T odd I O = some U) :
    AtomicFamily T odd I O U ∧ ∀ W, AtomicFamily T odd I O W →
      Cut.capacity es U ≤ Cut.capacity es W := by
  have hsep : ∀ U, GR.ForcedFamily I O U →
      (∃ a, U a = true) ∧ (∃ b, U b = false) :=
    fun U hU => ⟨⟨s,hU.1 s hi⟩,⟨t,hU.2 t ho⟩⟩
  have h := GR.parity_oracle_some_correct (GR.forced_family_lattice I O)
    (GR.cut_objective_submodular es _) (GR.terminal_parity_modular T)
    (ordinary_cut_oracle_spec engine es I O) odd hsep U hU
  refine ⟨(GR.atomic_family_iff_forced_parity T odd I O U).mpr ⟨h.1,h.2.1⟩,?_⟩
  intro W hW
  have hw := (GR.atomic_family_iff_forced_parity T odd I O W).mp hW
  exact Int.ofNat_le.mp (h.2.2 W hw.1 hw.2)

/-- A semantic engine is already justified by the fully proved flow-existence
theorem. It is noncomputable and is not the efficient implementation. -/
noncomputable def existenceCutEngine : LeastCutEngine where
  solve := fun arcs s t => if hst : s ≠ t then
    Flow.residualSearch (Classical.choose (Flow.least_minimum_cut_exists arcs s t hst)) s
    else fun _ => false
  correct := by
    intro n arcs s t hst
    simpa only [dite_eq_left hst] using
      (Classical.choose_spec (Flow.least_minimum_cut_exists arcs s t hst)).2.2.1

end Paper2
