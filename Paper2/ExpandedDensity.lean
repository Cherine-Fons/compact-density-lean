import Paper2.ExpandedCopies

/-!
An independently enumerated explicit-copy density and its equality to the
compact density. Every Boolean subset of each expanded boundary is enumerated;
the maximum is then formed from the explicit cardinality-based objective.
This is a mathematical specification, not a compact or efficient algorithm.
-/

namespace Paper2

def consExplicitSelection {q : Nat} {qs : List Nat} (head : Fin q → Bool)
    (tail : ExplicitCopySelection qs) : ExplicitCopySelection (q :: qs)
  | .here i => head i
  | .there c => tail c

/-- Enumerate every explicit subset, not merely one representative per count vector. -/
def allExplicitSelections : (qs : List Nat) → List (ExplicitCopySelection qs)
  | [] => [fun c => nomatch c]
  | q :: qs => (allShores q).flatMap fun head =>
      (allExplicitSelections qs).map (consExplicitSelection head)

theorem mem_all_explicit_selections (qs : List Nat) (F : ExplicitCopySelection qs) :
    F ∈ allExplicitSelections qs := by
  induction qs with
  | nil =>
    have hF : F = (fun c : UnitCopy [] => nomatch c) := by
      funext c; cases c
    simp [allExplicitSelections, hF]
  | cons q qs ih =>
    let head : Fin q → Bool := fun i => F (.here i)
    let tail : ExplicitCopySelection qs := fun c => F (.there c)
    have heq : F = consExplicitSelection head tail := by
      funext c
      cases c <;> rfl
    rw [heq]
    apply List.mem_flatMap.mpr
    exact ⟨head, mem_allShores head,
      List.mem_map.mpr ⟨tail, ih tail, rfl⟩⟩

abbrev ExpandedPair {n : Nat} (G : CompactInstance n) :=
  (U : Shore n) × ExpandedBoundarySelection G.support U

def expandedPairScore {n : Nat} (G : CompactInstance n) (p : ExpandedPair G) : Rat :=
  expandedPairDensity G p.1 p.2

def allExpandedPairs {n : Nat} (G : CompactInstance n) : List (ExpandedPair G) :=
  (allShores n).flatMap fun U =>
    (allExplicitSelections (boundaryCapacities G.support U)).map (fun F => ⟨U, F⟩)

theorem mem_all_expanded_pairs {n : Nat} (G : CompactInstance n)
    (p : ExpandedPair G) : p ∈ allExpandedPairs G := by
  exact List.mem_flatMap.mpr ⟨p.1, mem_allShores p.1,
    List.mem_map.mpr ⟨p.2, mem_all_explicit_selections _ p.2, rfl⟩⟩

noncomputable def expandedCandidates {n : Nat} (G : CompactInstance n) :
    List (ExpandedPair G) := by
  classical
  exact (allExpandedPairs G).filter fun p => decide (ExpandedAdmissible G p.1 p.2)

theorem mem_expanded_candidates_iff {n : Nat} (G : CompactInstance n)
    (p : ExpandedPair G) : p ∈ expandedCandidates G ↔ ExpandedAdmissible G p.1 p.2 := by
  classical
  simp [expandedCandidates, mem_all_expanded_pairs]

theorem expanded_candidates_empty_iff {n : Nat} (G : CompactInstance n) :
    expandedCandidates G = [] ↔
      ¬ ∃ U, ∃ F : ExpandedBoundarySelection G.support U, ExpandedAdmissible G U F := by
  constructor
  · intro hempty hex
    obtain ⟨U, F, hF⟩ := hex
    have hmem := (mem_expanded_candidates_iff G ⟨U, F⟩).mpr hF
    simp [hempty] at hmem
  · intro hnone
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    exact hnone ⟨p.1, p.2, (mem_expanded_candidates_iff G p).mp hp⟩

noncomputable def expandedBestPair {n : Nat} (G : CompactInstance n) :
    Option (ExpandedPair G) := finiteArgmax (expandedPairScore G) (expandedCandidates G)

/-- The expanded density is independently defined by explicit subset enumeration. -/
noncomputable def expandedGlobalDensity {n : Nat} (G : CompactInstance n) : Rat :=
  match expandedBestPair G with
  | none => 0
  | some p => expandedPairScore G p

theorem expanded_best_pair_none_iff {n : Nat} (G : CompactInstance n) :
    expandedBestPair G = none ↔
      ¬ ∃ U, ∃ F : ExpandedBoundarySelection G.support U, ExpandedAdmissible G U F := by
  rw [expandedBestPair, finiteArgmax_none_iff, expanded_candidates_empty_iff]

theorem expanded_global_density_of_empty {n : Nat} (G : CompactInstance n)
    (hempty : ¬ ∃ U, ∃ F : ExpandedBoundarySelection G.support U, ExpandedAdmissible G U F) :
    expandedGlobalDensity G = 0 := by
  simp [expandedGlobalDensity, (expanded_best_pair_none_iff G).mpr hempty]

theorem expanded_best_pair_admissible {n : Nat} (G : CompactInstance n)
    (p : ExpandedPair G) (hp : expandedBestPair G = some p) :
    ExpandedAdmissible G p.1 p.2 := by
  exact (mem_expanded_candidates_iff G p).mp
    (finiteArgmax_mem (expandedPairScore G) (expandedCandidates G) p hp)

theorem expanded_global_density_dominates {n : Nat} (G : CompactInstance n)
    (U : Shore n) (F : ExpandedBoundarySelection G.support U) (hF : ExpandedAdmissible G U F) :
    expandedPairDensity G U F ≤ expandedGlobalDensity G := by
  have hmem := (mem_expanded_candidates_iff G ⟨U, F⟩).mpr hF
  cases hbest : expandedBestPair G with
  | none => exact False.elim ((expanded_best_pair_none_iff G).mp hbest ⟨U, F, hF⟩)
  | some p =>
    have hmax := finiteArgmax_dominates (expandedPairScore G) (expandedCandidates G)
      p hbest ⟨U, F⟩ hmem
    simpa [expandedGlobalDensity, hbest, expandedPairScore] using hmax

theorem expanded_global_density_attained {n : Nat} (G : CompactInstance n)
    (hne : ∃ U, ∃ F : ExpandedBoundarySelection G.support U, ExpandedAdmissible G U F) :
    ∃ U, ∃ F : ExpandedBoundarySelection G.support U, ExpandedAdmissible G U F ∧
      expandedPairDensity G U F = expandedGlobalDensity G := by
  cases hbest : expandedBestPair G with
  | none => exact False.elim ((expanded_best_pair_none_iff G).mp hbest hne)
  | some p =>
    refine ⟨p.1, p.2, expanded_best_pair_admissible G p hbest, ?_⟩
    simp [expandedGlobalDensity, hbest, expandedPairScore]

/-- Exact compact/expanded-copy equivalence, including the empty-family convention.
No active-capacity assumption is required for this representation theorem. -/
theorem compact_expanded_density_equivalence {n : Nat} (G : CompactInstance n) :
    globalDensity G = expandedGlobalDensity G := by
  classical
  by_cases hne : ∃ U ys, CompactAdmissible G U ys
  · have he := (expanded_family_nonempty_iff G).mpr hne
    apply Rat.le_antisymm
    · obtain ⟨U, ys, hy, hval⟩ := globalDensity_attained G hne
      obtain ⟨F, hF, _, hFval⟩ := compact_admissible_has_expanded G U ys hy
      rw [← hval, ← hFval]
      exact expanded_global_density_dominates G U F hF
    · obtain ⟨U, F, hF, hval⟩ := expanded_global_density_attained G he
      rw [← hval, expanded_pair_density_eq]
      exact globalDensity_dominates G U (expandedCompactCounts G.support U F)
        ((expanded_admissible_iff_compact G U F).mp hF)
  · have he : ¬ ∃ U, ∃ F : ExpandedBoundarySelection G.support U, ExpandedAdmissible G U F :=
      fun h => hne ((expanded_family_nonempty_iff G).mp h)
    rw [globalDensity_of_empty G hne, expanded_global_density_of_empty G he]

end Paper2
