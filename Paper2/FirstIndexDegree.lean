import Paper2.IndexDegreeSolver

/-! Literal vertex order for the degree part of the fractional index. -/
set_option autoImplicit false

namespace Paper2
namespace FirstIndexDegree

/-- The strict prefix excludes every earlier occurrence attaining the maximum. -/
def FirstMaximum {α : Type} (score : α → Rat) (vs : List α) (v : α) : Prop :=
  ∃ pre post, vs = pre ++ v :: post ∧
    (∀ u ∈ pre, score u < score v) ∧ (∀ u ∈ vs, score u ≤ score v)

theorem scan_none_iff {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (vs : List (Fin n)) : degreeScanFrom G degrees vs = none ↔ vs = [] := by
  cases vs with
  | nil => simp [degreeScanFrom]
  | cons a rest =>
    cases h : degreeScanFrom G degrees rest with
    | none => simp [degreeScanFrom,h]
    | some b => simp only [degreeScanFrom,h]; split <;> simp

theorem scan_first_maximum {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (vs : List (Fin n)) (v : Fin n)
    (hv : degreeScanFrom G degrees vs = some v) : FirstMaximum (vertexDegreeRatio G) vs v := by
  induction vs generalizing v with
  | nil => simp [degreeScanFrom] at hv
  | cons a rest ih =>
    cases h : degreeScanFrom G degrees rest with
    | none =>
      have he := (scan_none_iff G degrees rest).mp h
      subst rest
      simp only [degreeScanFrom,Option.some.injEq] at hv
      subst v
      exact ⟨[],[],rfl,by simp,by simp⟩
    | some b =>
      obtain ⟨pre,post,he,hpre,hm⟩ := ih b h
      simp only [degreeScanFrom,h,cached_degree_cross_comparison G degrees hd b a] at hv
      split at hv
      · rename_i hba
        have heq := Option.some.inj hv
        subst v
        refine ⟨[],rest,rfl,by simp,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hr
        · exact Rat.le_refl
        · exact Rat.le_trans (hm _ hr) hba
      · rename_i hba
        have heq := Option.some.inj hv
        subst v
        have hab : vertexDegreeRatio G a < vertexDegreeRatio G b := by grind
        refine ⟨a :: pre,post,by simp [he],?_,?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hp
          · exact hab
          · exact hpre _ hp
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hr
          · exact Rat.le_of_lt hab
          · exact hm _ hr

theorem winner_first {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) :
    FirstMaximum (vertexDegreeRatio G) (List.finRange n) (degreeWinnerFrom G degrees hd) :=
  scan_first_maximum G degrees hd _ _ (degree_winner_from_selected G degrees hd)

theorem winner_strict_prefix {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (u : Fin n)
    (hu : u < degreeWinnerFrom G degrees hd) :
    vertexDegreeRatio G u < degreeBound G := by
  obtain ⟨pre,post,he,hpre,_⟩ := winner_first G degrees hd
  have hm := List.mem_finRange u
  have ho := List.pairwise_lt_finRange n
  rw [he] at hm ho
  have hp : u ∈ pre := by
    rcases List.mem_append.mp hm with hp | ht
    · exact hp
    · rcases List.mem_cons.mp ht with hv | hs
      · omega
      · have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 u hs
        omega
  rw [← degree_winner_from_value G degrees hd]
  exact hpre u hp

/-- Rational degree bound of the checkpoint-11 suffix-priority comparison. -/
def suffixDegreeBound {n : Nat} (G : CompactInstance n) : Rat :=
  match finiteArgmax (vertexDegreeRatio G) (List.finRange n) with
  | none => 0
  | some v => vertexDegreeRatio G v

theorem suffix_degree_bound_eq {n : Nat} (G : CompactInstance n) :
    suffixDegreeBound G = degreeBound G := by
  unfold suffixDegreeBound
  cases h : finiteArgmax (vertexDegreeRatio G) (List.finRange n) with
  | none =>
    have he := (finiteArgmax_none_iff (vertexDegreeRatio G) _).mp h
    obtain ⟨v,_⟩ := whole_shore_nonempty G
    have hv := List.mem_finRange v
    simp [he] at hv
  | some v =>
    apply Rat.le_antisymm (vertex_degree_ratio_le_bound G v)
    exact (degree_bound_le_iff G _).mpr (fun u =>
      finiteArgmax_dominates (vertexDegreeRatio G) (List.finRange n) v h u (List.mem_finRange u))

/-- Direct order guarantee for the actual counted scan on any supplied order. -/
theorem counted_scan_first {n : Nat} (G : CompactInstance n) (table : Vector Nat n)
    (hd : ∀ v, degreeRead table v = vertexDegree G.support v)
    (vs : List (Fin n)) (v : Fin n) (hv : (IndexDegreeCost.scan G table vs).value = some v) :
    FirstMaximum (vertexDegreeRatio G) vs v := by
  rw [IndexDegreeCost.scan_refines] at hv
  exact scan_first_maximum G _ hd vs v hv

theorem counted_winner_first {n : Nat} (G : CompactInstance n) (table : Vector Nat n)
    (hd : ∀ v, degreeRead table v = vertexDegree G.support v) :
    FirstMaximum (vertexDegreeRatio G) (List.finRange n) (IndexDegreeCost.winner G table hd).value := by
  rw [IndexDegreeCost.winner_refines]
  exact winner_first G _ hd

end FirstIndexDegree
end Paper2
