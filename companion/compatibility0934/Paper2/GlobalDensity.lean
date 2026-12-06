import Paper2.FiniteSelections

/-!
Global modified set-pair density in the concrete compact representation.

This is a noncomputable semantic specification: it enumerates all shores and
uses a witness supplied by the already proved fixed-shore endpoint theorem.
It does not implement the paper's strongly polynomial algorithm. The finite
maximum and its attainment are proved here rather than assumed.
-/

namespace Paper2

abbrev CompactPair (n : Nat) := Shore n × List Int

def pairScore {n : Nat} (G : CompactInstance n) (p : CompactPair n) : Rat :=
  compactPairDensity G p.1 p.2

/-- Select a witness from the proved fixed-shore maximum theorem. -/
noncomputable def shoreMaxCounts {n : Nat} (G : CompactInstance n) (U : Shore n)
    (h : ∃ ys, CompactAdmissible G U ys) : List Int :=
  Classical.choose (fixed_shore_endpoint_maximum G U h)

theorem shoreMaxCounts_admissible {n : Nat} (G : CompactInstance n) (U : Shore n)
    (h : ∃ ys, CompactAdmissible G U ys) :
    CompactAdmissible G U (shoreMaxCounts G U h) := by
  exact (Classical.choose_spec (fixed_shore_endpoint_maximum G U h)).1

theorem shoreMaxCounts_dominates {n : Nat} (G : CompactInstance n) (U : Shore n)
    (h : ∃ ys, CompactAdmissible G U ys) (ys : List Int)
    (hy : CompactAdmissible G U ys) :
    compactPairDensity G U ys ≤ compactPairDensity G U (shoreMaxCounts G U h) := by
  exact (Classical.choose_spec (fixed_shore_endpoint_maximum G U h)).2.2 ys hy

/-- One maximizing pair for a feasible shore, or no pair for an infeasible shore. -/
noncomputable def shoreCandidates {n : Nat} (G : CompactInstance n)
    (U : Shore n) : List (CompactPair n) := by
  classical
  exact if h : ∃ ys, CompactAdmissible G U ys then
    [(U, shoreMaxCounts G U h)] else []

noncomputable def globalCandidates {n : Nat} (G : CompactInstance n) :
    List (CompactPair n) :=
  (allShores n).flatMap (shoreCandidates G)

theorem shore_candidate_admissible {n : Nat} (G : CompactInstance n)
    (U : Shore n) (p : CompactPair n) (hp : p ∈ shoreCandidates G U) :
    CompactAdmissible G p.1 p.2 := by
  classical
  unfold shoreCandidates at hp
  split at hp
  · rename_i h
    simp only [List.mem_singleton] at hp
    subst p
    exact shoreMaxCounts_admissible G U h
  · simp at hp

/-- Every enumerated global candidate is an actual admissible compact pair. -/
theorem global_candidate_admissible {n : Nat} (G : CompactInstance n)
    (p : CompactPair n) (hp : p ∈ globalCandidates G) :
    CompactAdmissible G p.1 p.2 := by
  obtain ⟨U, _, hU⟩ := List.mem_flatMap.mp hp
  exact shore_candidate_admissible G U p hU

/-- Every admissible pair is dominated by a candidate on its own shore. -/
theorem admissible_has_dominating_candidate {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    ∃ p : CompactPair n, p ∈ globalCandidates G ∧
      compactPairDensity G U ys ≤ pairScore G p := by
  classical
  let h : ∃ zs, CompactAdmissible G U zs := ⟨ys, hy⟩
  let p : CompactPair n := (U, shoreMaxCounts G U h)
  have hp : p ∈ shoreCandidates G U := by
    simp [shoreCandidates, h, p]
  refine ⟨p, List.mem_flatMap.mpr ⟨U, mem_allShores U, hp⟩, ?_⟩
  exact shoreMaxCounts_dominates G U h ys hy

/-- The finite candidate list is empty exactly when the original admissible family is empty. -/
theorem globalCandidates_empty_iff {n : Nat} (G : CompactInstance n) :
    globalCandidates G = [] ↔ ¬ ∃ U ys, CompactAdmissible G U ys := by
  constructor
  · intro hempty hex
    obtain ⟨U, ys, hy⟩ := hex
    obtain ⟨p, hp, _⟩ := admissible_has_dominating_candidate G U ys hy
    simp [hempty] at hp
  · intro hnone
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    exact hnone ⟨p.1, p.2, global_candidate_admissible G p hp⟩

noncomputable def globalBestPair {n : Nat} (G : CompactInstance n) :
    Option (CompactPair n) :=
  finiteArgmax (pairScore G) (globalCandidates G)

/-- The exact global density, with zero for an empty admissible family. -/
noncomputable def globalDensity {n : Nat} (G : CompactInstance n) : Rat :=
  match globalBestPair G with
  | none => 0
  | some p => pairScore G p

theorem globalBestPair_none_iff {n : Nat} (G : CompactInstance n) :
    globalBestPair G = none ↔ ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [globalBestPair, finiteArgmax_none_iff, globalCandidates_empty_iff]

theorem globalDensity_of_empty {n : Nat} (G : CompactInstance n)
    (h : ¬ ∃ U ys, CompactAdmissible G U ys) : globalDensity G = 0 := by
  unfold globalDensity
  rw [(globalBestPair_none_iff G).mpr h]

/-- Every returned semantic optimizer is an actual admissible pair. -/
theorem globalBestPair_admissible {n : Nat} (G : CompactInstance n)
    (p : CompactPair n) (hp : globalBestPair G = some p) :
    CompactAdmissible G p.1 p.2 := by
  exact global_candidate_admissible G p
    (finiteArgmax_mem (pairScore G) (globalCandidates G) p hp)

/-- The semantic optimum dominates every admissible pair. -/
theorem globalDensity_dominates {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    compactPairDensity G U ys ≤ globalDensity G := by
  obtain ⟨q, hq, hle⟩ := admissible_has_dominating_candidate G U ys hy
  cases hbest : globalBestPair G with
  | none =>
    exact False.elim ((globalBestPair_none_iff G).mp hbest ⟨U, ys, hy⟩)
  | some p =>
    have hmax := finiteArgmax_dominates (pairScore G) (globalCandidates G) p hbest q hq
    have hg : globalDensity G = pairScore G p := by simp [globalDensity, hbest]
    rw [hg]
    exact Rat.le_trans hle hmax

/-- If the admissible family is nonempty, the specified global density is attained. -/
theorem globalDensity_attained {n : Nat} (G : CompactInstance n)
    (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U ys, CompactAdmissible G U ys ∧ compactPairDensity G U ys = globalDensity G := by
  cases hbest : globalBestPair G with
  | none => exact False.elim ((globalBestPair_none_iff G).mp hbest hne)
  | some p =>
    refine ⟨p.1, p.2, globalBestPair_admissible G p hbest, ?_⟩
    simp [globalDensity, hbest, pairScore]

end Paper2
