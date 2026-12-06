import Paper2Math.LRTBlossomScan
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.CharP.Two

/-! Exact parity switching and reconstruction for the two-cost LRT problem.
Every forbidden alternative stays forbidden; all numerical values are natural
integers after one common positive clearing factor. -/
noncomputable section
open scoped BigOperators symmDiff
namespace Paper2Math.LRT

structure OriginalInstance (V E : Type) where
  order : InputOrder E
  left : E → V
  right : E → V
  cost0 : E → Nat
  cost1 : E → Nat
  allowed : E → Bool
  terminal : V → ZMod 2

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def baseline (D : OriginalInstance V E) (e : E) : Bool :=
  D.allowed e && decide (D.cost1 e < D.cost0 e)

def baselineSet (D : OriginalInstance V E) : Finset E := Finset.univ.filter (fun e => baseline D e)

def incidenceParity (left right : E → V) (F : Finset E) (v : V) : ZMod 2 :=
  ∑ e ∈ F, ((if left e = v then 1 else 0) + (if right e = v then 1 else 0))

def reduced (D : OriginalInstance V E) : ReducedInstance V E where
  order := D.order
  left := D.left
  right := D.right
  weight e := if baseline D e then D.cost1 e else D.cost0 e
  fee e := if baseline D e then D.cost0 e - D.cost1 e else D.cost1 e - D.cost0 e
  allowed := D.allowed
  terminal v := D.terminal v + incidenceParity D.left D.right (baselineSet D) v

def baselineCut (D : OriginalInstance V E) (U : V → Bool) : Finset E :=
  (baselineSet D).filter (fun e => crossing (reduced D) U e)

def switchFlips (D : OriginalInstance V E) (U : V → Bool) (F : Finset E) : Finset E :=
  F ∆ baselineCut D U

def OriginalBlossom (D : OriginalInstance V E) (U : V → Bool) (F : Finset E) : Prop :=
  AllowedFlips (reduced D) U F ∧ linearParity D.terminal U + (F.card : ZMod 2) ≠ 0

def originalCost (D : OriginalInstance V E) (U : V → Bool) (F : Finset E) : Nat :=
  ∑ e, if crossing (reduced D) U e then (if e ∈ F then D.cost1 e else D.cost0 e) else 0

omit [Fintype E] [DecidableEq E] in
theorem incidence_parity_total (left right : E → V) (F : Finset E) :
    (∑ v, incidenceParity left right F v) = 0 := by
  unfold incidenceParity
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  decide

omit [Fintype E] [DecidableEq E] in
theorem incidence_parity_cut (left right : E → V) (F : Finset E) (U : V → Bool) :
    linearParity (incidenceParity left right F) U =
      ∑ e ∈ F, bit (xor (U (left e)) (U (right e))) := by
  unfold linearParity incidenceParity
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact (bit_xor _ _).symm

omit [Fintype V] [DecidableEq V] in
theorem card_zmod_sum (F : Finset E) : (F.card : ZMod 2) =
    ∑ e, bit (decide (e ∈ F)) := by
  simp [bit]

omit [Fintype V] [DecidableEq V] in
theorem symmDiff_card_parity (F H : Finset E) :
    ((F ∆ H).card : ZMod 2) = (F.card : ZMod 2) + (H.card : ZMod 2) := by
  simp only [card_zmod_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hf : e ∈ F <;> by_cases hh : e ∈ H <;> simp [Finset.mem_symmDiff, hf, hh, bit, CharTwo.add_self_eq_zero]

omit [DecidableEq E] in
theorem reduced_terminal_even (D : OriginalInstance V E)
    (heven : (∑ v, D.terminal v) = 0) : (∑ v, (reduced D).terminal v) = 0 := by
  simp only [reduced, Finset.sum_add_distrib, heven, incidence_parity_total, add_zero]

omit [DecidableEq E] in
theorem switched_shore_parity (D : OriginalInstance V E) (U : V → Bool) :
    linearParity (reduced D).terminal U =
      linearParity D.terminal U + ((baselineCut D U).card : ZMod 2) := by
  unfold linearParity
  simp only [reduced, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [← linearParity, incidence_parity_cut]
  simp [baselineCut, Finset.card_filter, bit, crossing, reduced, Nat.cast_sum]

omit [Fintype V] [DecidableEq E] in
theorem baseline_cut_allowed (D : OriginalInstance V E) (U : V → Bool) :
    AllowedFlips (reduced D) U (baselineCut D U) := by
  intro e he
  obtain ⟨he,hcross⟩ := Finset.mem_filter.mp he
  have hbase := (Finset.mem_filter.mp he).2
  exact ⟨(Bool.and_eq_true_iff.mp hbase).1, hcross⟩

omit [Fintype V] in
theorem switch_flips_allowed (D : OriginalInstance V E) (U : V → Bool) (F : Finset E)
    (hF : AllowedFlips (reduced D) U F) : AllowedFlips (reduced D) U (switchFlips D U F) := by
  intro e he
  rcases Finset.mem_union.mp (Finset.symmDiff_subset_union he) with hf | hb
  · exact hF e hf
  · exact baseline_cut_allowed D U e hb

omit [Fintype V] in
theorem switch_flips_involutive (D : OriginalInstance V E) (U : V → Bool) (F : Finset E) :
    switchFlips D U (switchFlips D U F) = F := by
  simp [switchFlips]

theorem switched_blossom_iff (D : OriginalInstance V E) (U : V → Bool) (F : Finset E) :
    OriginalBlossom D U F ↔ Blossom (reduced D) U (switchFlips D U F) := by
  have hp : linearParity (reduced D).terminal U + ((switchFlips D U F).card : ZMod 2) =
      linearParity D.terminal U + (F.card : ZMod 2) := by
    rw [switched_shore_parity, switchFlips, symmDiff_card_parity]
    calc
      _ = (linearParity D.terminal U + (F.card : ZMod 2)) +
          (((baselineCut D U).card : ZMod 2) + ((baselineCut D U).card : ZMod 2)) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  constructor
  · rintro ⟨ha,ho⟩
    exact ⟨switch_flips_allowed D U F ha, hp ▸ ho⟩
  · rintro ⟨ha,ho⟩
    have hh := switch_flips_allowed D U (switchFlips D U F) ha
    rw [switch_flips_involutive] at hh
    exact ⟨hh, hp ▸ ho⟩

omit [Fintype V] in
theorem original_cost_switch (D : OriginalInstance V E) (U : V → Bool) (F : Finset E)
    (hF : AllowedFlips (reduced D) U F) :
    originalCost D U F = blossomCost (reduced D) U (switchFlips D U F) := by
  classical
  unfold originalCost blossomCost baseCost
  have hs : (∑ e ∈ switchFlips D U F, (reduced D).fee e) =
      ∑ e, if e ∈ switchFlips D U F then (reduced D).fee e else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp
  rw [hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change (if crossing (reduced D) U e then (if e ∈ F then D.cost1 e else D.cost0 e) else 0) =
    (if crossing (reduced D) U e then (if baseline D e then D.cost1 e else D.cost0 e) else 0) +
    (if e ∈ switchFlips D U F then
      (if baseline D e then D.cost0 e - D.cost1 e else D.cost1 e - D.cost0 e) else 0)
  by_cases hx : crossing (reduced D) U e = true
  · have hmem : e ∈ baselineCut D U ↔ baseline D e = true := by
      simp [baselineCut, baselineSet, hx]
    by_cases hf : e ∈ F
    · have hal : D.allowed e = true := (hF e hf).1
      cases hb : baseline D e with
      | false =>
        have hcost : D.cost0 e ≤ D.cost1 e := by
          have hh : decide (D.cost1 e < D.cost0 e) = false := by simpa [baseline, hal] using hb
          simp only [decide_eq_false_iff_not] at hh
          omega
        simp [hx, hf, switchFlips, Finset.mem_symmDiff, hmem, hb]
        omega
      | true => simp [hx, hf, switchFlips, Finset.mem_symmDiff, hmem, hb]
    · cases hb : baseline D e with
      | false => simp [hx, hf, switchFlips, Finset.mem_symmDiff, hmem, hb]
      | true =>
        have hcost : D.cost1 e ≤ D.cost0 e := by
          have hh := (Bool.and_eq_true_iff.mp hb).2
          change decide (D.cost1 e < D.cost0 e) = true at hh
          have hh' := of_decide_eq_true hh
          omega
        simp [hx, hf, switchFlips, Finset.mem_symmDiff, hmem, hb]
        omega
  · have hf : e ∉ F := fun he => hx (hF e he).2
    have hb : e ∉ baselineCut D U := by simp [baselineCut, hx]
    simp [hx, switchFlips, Finset.mem_symmDiff, hf, hb]

/-- Reconstruct the original two-cost blossom from a reduced solution, exactly
preserving its cleared objective value and its admissibility. -/
theorem original_blossom_of_reduced (D : OriginalInstance V E) (U : V → Bool) (F : Finset E)
    (hF : Blossom (reduced D) U F) :
    OriginalBlossom D U (switchFlips D U F) ∧
      originalCost D U (switchFlips D U F) = blossomCost (reduced D) U F := by
  have hb : OriginalBlossom D U (switchFlips D U F) := by
    apply (switched_blossom_iff D U _).mpr
    simpa only [switch_flips_involutive] using hF
  refine ⟨hb, ?_⟩
  rw [original_cost_switch D U _ hb.1, switch_flips_involutive]

end Paper2Math.LRT
