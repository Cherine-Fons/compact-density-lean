import Paper2Math.OrdinaryMatching
import Paper2Math.MixtureSaturation

/-! Saturated degree coordinates of an ordinary-matching probability law. -/
noncomputable section
open scoped BigOperators
open OAI.MatchingEntropy
namespace Paper2Math.Ordinary
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] in
theorem indicator_degree_card (G : LooplessGraph V E) (M : Matching G) (v : V) :
    G.degree (indicator G M) v = ((M.val.filter (G.Incident v)).card : ℝ) := by
  classical
  unfold LooplessGraph.degree indicator
  have he (e : E) : (if G.Incident v e then (if e ∈ M.val then (1:ℝ) else 0) else 0) =
      (if e ∈ M.val ∧ G.Incident v e then (1:ℝ) else 0) := by
    by_cases hm : e ∈ M.val <;> by_cases hi : G.Incident v e <;> simp [hm, hi]
  simp_rw [he]
  simp
  congr 1
  ext e
  simp

omit [Fintype V] in
theorem indicator_degree_le_one (G : LooplessGraph V E) (M : Matching G) (v : V) :
    G.degree (indicator G M) v ≤ 1 := by
  rw [indicator_degree_card]
  exact_mod_cast M.property v

omit [Fintype V] [DecidableEq E] in
theorem degree_mean {I : Type*} [Fintype I]
    (G : LooplessGraph V E) (p : I → ℝ) (y : I → E → ℝ) (v : V) :
    G.degree (fun e => ∑ i, p i * y i e) v = ∑ i, p i * G.degree (y i) v := by
  unfold LooplessGraph.degree
  have he (e : E) : (if G.Incident v e then ∑ i, p i * y i e else 0) =
      ∑ i, p i * (if G.Incident v e then y i e else 0) := by
    by_cases h : G.Incident v e <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

omit [Fintype V] in
/-- A positive probability matching must use a vertex whose averaged degree
is exactly one. This follows from the nonnegative probability law, not from an
assumption that the component matching is perfect. -/
theorem positive_matching_saturates {I : Type*} [Fintype I] [DecidableEq I]
    (G : LooplessGraph V E) (M : I → Matching G) (p : I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (x : E → ℝ) (hmarg : ∀ e, (∑ i, p i * indicator G (M i) e) = x e)
    (v : V) (hv : G.degree x v = 1) (i : I) (hip : 0 < p i) :
    ∃ e, e ∈ (M i).val ∧ G.Incident v e := by
  have hmean : ∑ j, p j * G.degree (indicator G (M j)) v = 1 := by
    rw [← degree_mean]
    simpa only [hmarg] using hv
  have hs := probability_maximum_saturated p
    (fun j => G.degree (indicator G (M j)) v) hp0 hp1
    (fun j => indicator_degree_le_one G (M j) v) hmean i hip
  rw [indicator_degree_card] at hs
  have hc : ((M i).val.filter (G.Incident v)).card = 1 := by exact_mod_cast hs
  have hn : ((M i).val.filter (G.Incident v)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hn
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

end Paper2Math.Ordinary
