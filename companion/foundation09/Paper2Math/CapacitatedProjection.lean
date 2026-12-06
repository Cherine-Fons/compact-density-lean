import Paper2Math.CapacitatedGraph
import Paper2Math.OrdinaryMixture
import Paper2Math.OrdinarySaturation
import Paper2Math.CopyGraphBridge

/-!
Projection of a saturated slot/incidence matching to an actual capacitated
matching of the original edges. Positive mixture components saturate all private
incidences; zero-weight components are replaced by the valid empty matching.
-/
noncomputable section
open scoped BigOperators
open OAI.MatchingEntropy
namespace Paper2Math.Capacitated
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def middle (G : LooplessGraph V E) (f : V → Nat) (e : E) : Edge G f := .inr (.inl e)

def edgeOrigin (G : LooplessGraph V E) (f : V → Nat) : Edge G f → E
  | .inl ⟨e,_⟩ => e
  | .inr (.inl e) => e
  | .inr (.inr ⟨e,_⟩) => e

def PortsSaturated (G : LooplessGraph V E) (f : V → Nat)
    (M : Ordinary.Matching (graph G f)) : Prop :=
  ∀ e b, ∃ a, a ∈ M.val ∧ (graph G f).Incident (.inr (e,b)) a

def projectionSet (G : LooplessGraph V E) (f : V → Nat)
    (M : Ordinary.Matching (graph G f)) : Finset E :=
  Finset.univ.filter fun e => middle G f e ∉ M.val

omit [Fintype V] in
@[simp] theorem mem_projectionSet (G : LooplessGraph V E) (f : V → Nat)
    (M : Ordinary.Matching (graph G f)) (e : E) :
    e ∈ projectionSet G f M ↔ middle G f e ∉ M.val := by simp [projectionSet]

omit [Fintype V] [Fintype E] in
theorem selected_has_left_arm (G : LooplessGraph V E) (f : V → Nat)
    (M : Ordinary.Matching (graph G f)) (hM : PortsSaturated G f M)
    (e : E) (he : middle G f e ∉ M.val) :
    ∃ i : Fin (f (G.left e)), Sum.inl (Sigma.mk e i) ∈ M.val := by
  obtain ⟨a, ha, hi⟩ := hM e false
  rcases a with ⟨e',i⟩ | (e' | ⟨e',i⟩)
  · have hh : e' = e := by simpa [graph, LooplessGraph.Incident] using hi
    subst e'
    exact ⟨i, ha⟩
  · have hh : e' = e := by simpa [graph, LooplessGraph.Incident] using hi
    subst e'
    exact False.elim (he ha)
  · simp [graph, LooplessGraph.Incident] at hi

omit [Fintype V] [Fintype E] in
theorem selected_has_right_arm (G : LooplessGraph V E) (f : V → Nat)
    (M : Ordinary.Matching (graph G f)) (hM : PortsSaturated G f M)
    (e : E) (he : middle G f e ∉ M.val) :
    ∃ i : Fin (f (G.right e)), Sum.inr (Sum.inr (Sigma.mk e i)) ∈ M.val := by
  obtain ⟨a, ha, hi⟩ := hM e true
  rcases a with ⟨e',i⟩ | (e' | ⟨e',i⟩)
  · simp [graph, LooplessGraph.Incident] at hi
  · have hh : e' = e := by simpa [graph, LooplessGraph.Incident] using hi
    subst e'
    exact False.elim (he ha)
  · have hh : e' = e := by simpa [graph, LooplessGraph.Incident] using hi
    subst e'
    exact ⟨i, ha⟩

omit [Fintype V] in
/-- Every selected original incidence consumes one actual slot at its endpoint.
Both edge identities and slot indices remain concrete in this witness. -/
theorem selected_uses_slot (G : LooplessGraph V E) (f : V → Nat)
    (M : Ordinary.Matching (graph G f)) (hM : PortsSaturated G f M)
    (v : V) (e : E) (he : e ∈ (projectionSet G f M).filter (G.Incident v)) :
    ∃ i : Fin (f v), ∃ a : Edge G f,
      a ∈ M.val ∧ (graph G f).Incident (.inl ⟨v,i⟩) a ∧ edgeOrigin G f a = e := by
  obtain ⟨he, hi⟩ := Finset.mem_filter.mp he
  have hnot := (mem_projectionSet G f M e).mp he
  rcases hi with hl | hr
  · subst v
    obtain ⟨i, ha⟩ := selected_has_left_arm G f M hM e hnot
    exact ⟨i, .inl ⟨e,i⟩, ha, by simp [graph, LooplessGraph.Incident], rfl⟩
  · subst v
    obtain ⟨i, ha⟩ := selected_has_right_arm G f M hM e hnot
    exact ⟨i, .inr (.inr ⟨e,i⟩), ha, by simp [graph, LooplessGraph.Incident], rfl⟩

omit [Fintype V] in
/-- Distinct selected original edges use distinct slots at every vertex. This
is the exact capacity argument and prevents any parallel copy being duplicated. -/
theorem projection_is_capacity_matching (G : LooplessGraph V E) (f : V → Nat)
    (M : Ordinary.Matching (graph G f)) (hM : PortsSaturated G f M) :
    IsCapacityMatching G f (projectionSet G f M) := by
  intro v
  let D := (projectionSet G f M).filter (G.Incident v)
  have hex (e : D) := selected_uses_slot G f M hM v e.val e.property
  let assign : D → Fin (f v) := fun e => (hex e).choose
  have ha (e : D) : ∃ a : Edge G f, a ∈ M.val ∧
      (graph G f).Incident (.inl ⟨v,assign e⟩) a ∧ edgeOrigin G f a = e.val :=
    (hex e).choose_spec
  have hinj : Function.Injective assign := by
    intro e d hed
    obtain ⟨a, ham, hai, hae⟩ := ha e
    obtain ⟨b, hbm, hbi, hbe⟩ := ha d
    rw [← hed] at hbi
    have hab : a = b := Finset.card_le_one.mp (M.property (.inl ⟨v,assign e⟩))
      a (Finset.mem_filter.mpr ⟨ham, hai⟩) b (Finset.mem_filter.mpr ⟨hbm, hbi⟩)
    apply Subtype.ext
    exact hae.symm.trans ((congrArg (edgeOrigin G f) hab).trans hbe)
  have hc := Fintype.card_le_of_injective assign hinj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc

def projectSaturated (G : LooplessGraph V E) (f : V → Nat)
    (M : Ordinary.Matching (graph G f)) (hM : PortsSaturated G f M) : CapacityMatching G f :=
  ⟨projectionSet G f M, projection_is_capacity_matching G f M hM⟩

def emptyCapacityMatching (G : LooplessGraph V E) (f : V → Nat) : CapacityMatching G f :=
  ⟨∅, by intro v; simp⟩

omit [Fintype V] in
theorem projection_indicator (G : LooplessGraph V E) (f : V → Nat)
    (M : Ordinary.Matching (graph G f)) (e : E) :
    (if e ∈ projectionSet G f M then (1:ℝ) else 0) =
      1 - Ordinary.indicator (graph G f) M (middle G f e) := by
  by_cases he : middle G f e ∈ M.val <;> simp [he, Ordinary.indicator]

omit [Fintype V] in
/-- Degree-one incidence marginals force saturation in each positive-weight
component of a genuine ordinary-matching probability law. -/
theorem positive_law_ports_saturated (G : LooplessGraph V E) (f : V → Nat)
    (x : E → ℝ) (p : Ordinary.Matching (graph G f) → ℝ)
    (hp0 : ∀ M, 0 ≤ p M) (hp1 : ∑ M, p M = 1)
    (hmarg : ∀ a, (∑ M, p M * Ordinary.indicator (graph G f) M a) = weight G f x a)
    (hports : ∀ e b, (graph G f).degree (weight G f x) (.inr (e,b)) = 1)
    (M : Ordinary.Matching (graph G f)) (hp : 0 < p M) : PortsSaturated G f M := by
  intro e b
  exact Ordinary.positive_matching_saturates (graph G f) id p hp0 hp1
    (weight G f x) hmarg (.inr (e,b)) (hports e b) M hp

/-- The entire probability law projects to actual capacity matchings with
exact original marginals. Zero-weight components become the valid empty set. -/
theorem constraints_project_law (G : LooplessGraph V E) (f : V → Nat)
    (x : E → ℝ) (hx : Ordinary.Constraints (graph G f) (weight G f x))
    (hports : ∀ e b, (graph G f).degree (weight G f x) (.inr (e,b)) = 1) :
    ∃ p : Ordinary.Matching (graph G f) → ℝ,
      ∃ P : Ordinary.Matching (graph G f) → CapacityMatching G f,
        (∀ M, 0 ≤ p M) ∧ (∑ M, p M = 1) ∧
        ∀ e, (∑ M, p M * (if e ∈ (P M).val then 1 else 0)) = x e := by
  obtain ⟨p, hp0, hp1, hmarg⟩ := Ordinary.constraints_law (graph G f) (weight G f x) hx
  let P : Ordinary.Matching (graph G f) → CapacityMatching G f := fun M =>
    if hp : 0 < p M then
      projectSaturated G f M (positive_law_ports_saturated G f x p hp0 hp1 hmarg hports M hp)
    else emptyCapacityMatching G f
  refine ⟨p, P, hp0, hp1, ?_⟩
  intro e
  have heq (M : Ordinary.Matching (graph G f)) :
      p M * (if e ∈ (P M).val then (1:ℝ) else 0) =
        p M * (1 - Ordinary.indicator (graph G f) M (middle G f e)) := by
    by_cases hp : 0 < p M
    · simp only [P, dite_eq_left hp, projectSaturated]
      rw [projection_indicator]
    · have hz : p M = 0 := le_antisymm (le_of_not_gt hp) (hp0 M)
      simp [hz]
  simp_rw [heq, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, hp1, hmarg]
  simp [middle, weight]

end Paper2Math.Capacitated
