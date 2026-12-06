import Paper2.FirstEndpointCounts
import Paper2.ExecutableDensitySolver
import Paper2.ExecutableOutputBits

/-!
Global assembly with the manuscript's first-edge L1 witness constructor.

Only successful transformed-branch witness reconstruction changes. The unit
initializer, branch oracle calls/order, H2 candidate, literal cross-product
comparisons, and strict tie retention remain the established operations.

The preservation relation deliberately records literal fractions and shores,
not count-list equality: a winning L1 count vector is allowed to change. A
ghost fold carrying candidate positions proves the same candidate origin is
chosen, including ties, and erases exactly to the actual selector.
-/

namespace Paper2
namespace FirstEndpointGlobal

/-- The two candidate fields that control comparisons and preserve the shore. -/
def signature {n : Nat} {G : CompactInstance n} (c : DensityCandidate G) :
    DensityFraction × Shore n := (c.value, c.shore)

theorem signature_eq_iff {n : Nat} {G : CompactInstance n} (c d : DensityCandidate G) :
    signature c = signature d ↔ c.value = d.value ∧ c.shore = d.shore := by
  simp only [signature, Prod.mk.injEq]

theorem choose_signature_eq {n : Nat} {G : CompactInstance n}
    (a b c d : DensityCandidate G)
    (hab : signature a = signature b) (hcd : signature c = signature d) :
    signature (chooseCandidate a c) = signature (chooseCandidate b d) := by
  have ha := (signature_eq_iff a b).1 hab
  have hc := (signature_eq_iff c d).1 hcd
  unfold chooseCandidate
  rw [ha.1, hc.1]
  split
  · exact hcd
  · exact hab

theorem select_signature_eq {n : Nat} {G : CompactInstance n}
    (a b : DensityCandidate G) (cs ds : List (DensityCandidate G))
    (hab : signature a = signature b) (hcs : cs.map signature = ds.map signature) :
    signature (selectCandidates a cs) = signature (selectCandidates b ds) := by
  induction cs generalizing a b ds with
  | nil =>
      cases ds with
      | nil => exact hab
      | cons d ds => simp at hcs
  | cons c cs ih =>
      cases ds with
      | nil => simp at hcs
      | cons d ds =>
          have hp := List.cons.inj hcs
          exact ih (chooseCandidate a c) (chooseCandidate b d) ds
            (choose_signature_eq a b c d hab hp.1) hp.2

/-- A proof-only copy of the exact selector carrying its input position.
Position zero is initialization; later positions follow the filtered candidate
list in its actual order. This is not extra work in the counted algorithm. -/
def selectWithOrigin {n : Nat} {G : CompactInstance n}
    (base : DensityCandidate G) (current next : Nat) :
    List (DensityCandidate G) → DensityCandidate G × Nat
  | [] => (base, current)
  | candidate :: rest =>
      if base.value.numerator*candidate.value.denominator <
          candidate.value.numerator*base.value.denominator then
        selectWithOrigin candidate next (next+1) rest
      else selectWithOrigin base current (next+1) rest

theorem select_with_origin_value {n : Nat} {G : CompactInstance n}
    (base : DensityCandidate G) (current next : Nat) (cs : List (DensityCandidate G)) :
    (selectWithOrigin base current next cs).1 = selectCandidates base cs := by
  induction cs generalizing base current next with
  | nil => rfl
  | cons c cs ih =>
      simp only [selectWithOrigin, selectCandidates, chooseCandidate]
      split <;> exact ih _ _ _

theorem select_origin_eq {n : Nat} {G : CompactInstance n}
    (a b : DensityCandidate G) (cs ds : List (DensityCandidate G))
    (hab : signature a = signature b) (hcs : cs.map signature = ds.map signature)
    (current next : Nat) :
    (selectWithOrigin a current next cs).2 = (selectWithOrigin b current next ds).2 := by
  induction cs generalizing a b ds current next with
  | nil =>
      cases ds with
      | nil => rfl
      | cons d ds => simp at hcs
  | cons c cs ih =>
      cases ds with
      | nil => simp at hcs
      | cons d ds =>
          have hp := List.cons.inj hcs
          have ha := (signature_eq_iff a b).1 hab
          have hc := (signature_eq_iff c d).1 hp.1
          simp only [selectWithOrigin]
          rw [ha.1, hc.1]
          split
          · exact ih c d ds hp.1 hp.2 _ _
          · exact ih a b ds hab hp.2 _ _

/-- Every literal comparison operand, not merely the final score, is preserved. -/
theorem comparison_products_eq {n : Nat} {G : CompactInstance n}
    (a b : DensityCandidate G) (cs ds : List (DensityCandidate G))
    (hab : signature a = signature b) (hcs : cs.map signature = ds.map signature) :
    candidateComparisonProducts a cs = candidateComparisonProducts b ds := by
  induction cs generalizing a b ds with
  | nil =>
      cases ds with
      | nil => rfl
      | cons d ds => simp at hcs
  | cons c cs ih =>
      cases ds with
      | nil => simp at hcs
      | cons d ds =>
          have hp := List.cons.inj hcs
          have ha := (signature_eq_iff a b).1 hab
          have hc := (signature_eq_iff c d).1 hp.1
          have ht := ih (chooseCandidate a c) (chooseCandidate b d) ds
            (choose_signature_eq a b c d hab hp.1) hp.2
          simp only [candidateComparisonProducts]
          rw [ht, ha.1, hc.1]

/-- Successful branches use the dedicated first-edge L1 count constructor. -/
def solvedBranchCandidate {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) : Option (DensityCandidate G) :=
  match h : solve j with
  | none => none
  | some U => some (candidateFromAdmissible G U (FirstEndpoint.counts G j U)
      (FirstEndpoint.counts_admissible G ha j U (hs.some_minimizes j U h).1))

theorem solved_branch_candidate_signature {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) :
    (solvedBranchCandidate G ha solve hs j).map signature =
      (Paper2.solvedBranchCandidate G ha solve hs j).map signature := by
  unfold solvedBranchCandidate Paper2.solvedBranchCandidate
  split
  · rename_i hn
    split
    · rfl
    · rename_i U hU
      rw [hn] at hU
      contradiction
  · rename_i U hU
    split
    · rename_i hn
      rw [hU] at hn
      contradiction
    · rename_i V hV
      have he : U = V := Option.some.inj (hU.symm.trans hV)
      subst V
      simp only [Option.map_some, signature, candidateFromAdmissible]
      rw [FirstEndpoint.fraction_eq_previous G ha j U (hs.some_minimizes j U hU).1]

theorem solved_branch_candidate_availability {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) :
    (solvedBranchCandidate G ha solve hs j).isSome = (solve j).isSome := by
  unfold solvedBranchCandidate
  split
  · rename_i hn
    exact (congrArg Option.isSome hn).symm
  · rename_i U hU
    exact (congrArg Option.isSome hU).symm

/-- Non-L1 candidates are entirely unchanged, including all count coordinates. -/
theorem solved_branch_candidate_other {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) (hj : j ≠ .low1) :
    solvedBranchCandidate G ha solve hs j = Paper2.solvedBranchCandidate G ha solve hs j := by
  cases j with
  | low0 => rfl
  | low1 => exact False.elim (hj rfl)
  | high0 => rfl
  | high1 => rfl

theorem solved_branch_candidate_counts {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) (c : DensityCandidate G)
    (hc : solvedBranchCandidate G ha solve hs j = some c) :
    solve j = some c.shore ∧ c.counts = FirstEndpoint.counts G j c.shore := by
  unfold solvedBranchCandidate at hc
  split at hc
  · contradiction
  · rename_i U hU
    cases hc
    exact ⟨hU, rfl⟩

/-- The actual successful L1 candidate decrements precisely the first crossing
support record, with no skipped earlier crossing edge. -/
theorem solved_low1_first_eligible {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (c : DensityCandidate G) (hc : solvedBranchCandidate G ha solve hs .low1 = some c) :
    ∃ before e after, G.support = before ++ e :: after ∧
      (∀ d ∈ before, edgeCrosses c.shore d = false) ∧ edgeCrosses c.shore e = true ∧
      c.counts = ((e.multiplicity : Int)-1) :: graphIntegerCapacities after c.shore := by
  have h := solved_branch_candidate_counts G ha solve hs .low1 c hc
  have hd := (hs.some_minimizes .low1 c.shore h.1).1
  obtain ⟨before, e, after, he, hb, hc', hy⟩ := FirstEndpoint.low1_first_eligible G c.shore hd
  exact ⟨before, e, after, he, hb, hc', h.2.trans hy⟩

def solvedBranchCandidates {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    List (DensityCandidate G) := densityBranches.filterMap (solvedBranchCandidate G ha solve hs)

private theorem map_filterMap_eq {α β γ : Type} (f g : α → Option β) (s : β → γ)
    (h : ∀ x, (f x).map s = (g x).map s) (xs : List α) :
    (xs.filterMap f).map s = (xs.filterMap g).map s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x
      cases hf : f x <;> cases hg : g x <;>
        simp [hf, hg] at hx ⊢
      · exact ih
      · exact ⟨hx, ih⟩

theorem solved_branch_candidates_signatures {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    (solvedBranchCandidates G ha solve hs).map signature =
      (Paper2.solvedBranchCandidates G ha solve hs).map signature :=
  map_filterMap_eq _ _ signature (solved_branch_candidate_signature G ha solve hs) densityBranches

def completedCandidates {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    List (DensityCandidate G) :=
  solvedBranchCandidates G ha solve hs ++ (solvedH2Candidate G degrees hd).toList

theorem completed_candidates_signatures {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    (completedCandidates G ha degrees hd solve hs).map signature =
      (Paper2.completedCandidates G ha degrees hd solve hs).map signature := by
  simp only [completedCandidates, Paper2.completedCandidates, List.map_append,
    solved_branch_candidates_signatures]

theorem completed_candidates_length {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    (completedCandidates G ha degrees hd solve hs).length ≤ 5 := by
  have he := congrArg List.length (completed_candidates_signatures G ha degrees hd solve hs)
  simp only [List.length_map] at he
  rw [he]
  exact Paper2.completed_candidates_length G ha degrees hd solve hs

def finishFromInitial {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) : DensityCandidate G :=
  selectCandidates (candidateFromAdmissible G p.1 p.2
    (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1)
    (completedCandidates G ha degrees hd solve hs)

theorem finish_from_initial_signature {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) :
    signature (finishFromInitial G ha degrees hd solve hs p hp) =
      signature (Paper2.finishFromInitial G ha degrees hd solve hs p hp) :=
  select_signature_eq _ _ _ _ rfl (completed_candidates_signatures G ha degrees hd solve hs)

/-- The same filtered candidate position wins. Availability and branch/H2 order
are unchanged, so this identifies the same source candidate, even under ties. -/
theorem finish_origin_unchanged {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) :
    (selectWithOrigin (candidateFromAdmissible G p.1 p.2
      (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1)
      0 1 (completedCandidates G ha degrees hd solve hs)).2 =
    (selectWithOrigin (candidateFromAdmissible G p.1 p.2
      (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1)
      0 1 (Paper2.completedCandidates G ha degrees hd solve hs)).2 :=
  select_origin_eq _ _ _ _ rfl (completed_candidates_signatures G ha degrees hd solve hs) 0 1

theorem finish_comparison_products_unchanged {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) :
    candidateComparisonProducts (candidateFromAdmissible G p.1 p.2
      (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1)
      (completedCandidates G ha degrees hd solve hs) =
      finishComparisonProducts G ha degrees hd solve hs p hp :=
  comparison_products_eq _ _ _ _ rfl (completed_candidates_signatures G ha degrees hd solve hs)

theorem finish_from_initial_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) :
    (finishFromInitial G ha degrees hd solve hs p hp).score = globalDensity G := by
  have h := (signature_eq_iff _ _).1 (finish_from_initial_signature G ha degrees hd solve hs p hp)
  change densityFractionValue (finishFromInitial G ha degrees hd solve hs p hp).value = _
  rw [h.1]
  exact Paper2.finish_from_initial_value G ha degrees hd solve hs p hp

/-- The selected witness is literally initialization, a corrected branch
candidate, or the unchanged H2 candidate. No final-witness normalization occurs. -/
theorem finish_from_initial_provenance {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) :
    finishFromInitial G ha degrees hd solve hs p hp = candidateFromAdmissible G p.1 p.2
      (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1 ∨
    (∃ j c, solvedBranchCandidate G ha solve hs j = some c ∧
      finishFromInitial G ha degrees hd solve hs p hp = c) ∨
    (∃ c, solvedH2Candidate G degrees hd = some c ∧
      finishFromInitial G ha degrees hd solve hs p hp = c) := by
  rcases select_candidates_is_input
    (candidateFromAdmissible G p.1 p.2
      (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1)
    (completedCandidates G ha degrees hd solve hs) with hbase | hmem
  · exact Or.inl hbase
  · rcases List.mem_append.mp hmem with hb | hh
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hb
      exact Or.inr (Or.inl ⟨j, _, hj, rfl⟩)
    · cases ho : solvedH2Candidate G degrees hd with
      | none => simp [ho] at hh
      | some c =>
          have he : finishFromInitial G ha degrees hd solve hs p hp = c := by
            simpa [ho, finishFromInitial] using hh
          exact Or.inr (Or.inr ⟨c, rfl, he⟩)

theorem solved_branch_candidate_literal {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) (c : DensityCandidate G)
    (hc : solvedBranchCandidate G ha solve hs j = some c) : LiteralCandidate c := by
  unfold solvedBranchCandidate at hc
  split at hc
  · contradiction
  · cases hc
    exact candidate_from_admissible_literal _ _ _ _

theorem completed_candidates_literal {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    ∀ c ∈ completedCandidates G ha degrees hd solve hs, LiteralCandidate c := by
  intro c hc
  rcases List.mem_append.mp hc with hb | hh
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hb
    exact solved_branch_candidate_literal G ha solve hs j c hj
  · cases ho : solvedH2Candidate G degrees hd with
    | none => simp [ho] at hh
    | some d =>
        have he : c = d := by simpa [ho] using hh
        subst c
        exact solved_h2_candidate_literal G degrees hd d ho

theorem finish_from_initial_literal {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) :
    LiteralCandidate (finishFromInitial G ha degrees hd solve hs p hp) := by
  apply select_candidates_literal
  · exact candidate_from_admissible_literal _ _ _ _
  · exact completed_candidates_literal G ha degrees hd solve hs

def globalDensitySolver {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) : DensityResult G :=
  match h : initialUnitWitnessFromDegrees G degrees with
  | none => .empty
  | some p => (finishFromInitial G ha degrees hd solve hs p h).result

def resultSignature {n : Nat} {G : CompactInstance n} (result : DensityResult G) :
    DensityFraction × Bool × Option (Shore n) :=
  (densityResultFraction result, densityResultReportsEmpty result,
    (densityResultWitness result).map Prod.fst)

theorem result_signature_eq_iff {n : Nat} {G : CompactInstance n} (r s : DensityResult G) :
    resultSignature r = resultSignature s ↔
    densityResultFraction r = densityResultFraction s ∧
    densityResultReportsEmpty r = densityResultReportsEmpty s ∧
    (densityResultWitness r).map Prod.fst = (densityResultWitness s).map Prod.fst := by
  simp only [resultSignature, Prod.mk.injEq]

/-- Literal N,D, status, and shore survive; the L1 count vector may change. -/
theorem global_density_solver_preserves {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    densityResultFraction (globalDensitySolver G ha degrees hd solve hs) =
      densityResultFraction (Paper2.globalDensitySolver G ha degrees hd solve hs) ∧
    densityResultReportsEmpty (globalDensitySolver G ha degrees hd solve hs) =
      densityResultReportsEmpty (Paper2.globalDensitySolver G ha degrees hd solve hs) ∧
    (densityResultWitness (globalDensitySolver G ha degrees hd solve hs)).map Prod.fst =
      (densityResultWitness (Paper2.globalDensitySolver G ha degrees hd solve hs)).map Prod.fst := by
  apply (result_signature_eq_iff _ _).1
  unfold globalDensitySolver Paper2.globalDensitySolver
  split
  · rename_i hn
    split
    · rfl
    · rename_i p hp
      rw [hn] at hp
      contradiction
  · rename_i p hp
    split
    · rename_i hn
      rw [hp] at hn
      contradiction
    · rename_i q hq
      have he : p = q := Option.some.inj (hp.symm.trans hq)
      subst q
      have h := (signature_eq_iff _ _).1 (finish_from_initial_signature G ha degrees hd solve hs p hp)
      exact Prod.ext h.1 (Prod.ext rfl (congrArg some h.2))

/-- Every returned nonempty result is literally one of the unchanged initializer,
the corrected branch candidates, or unchanged H2. The assembler does not rewrite
the final counts after selection. -/
theorem global_density_solver_provenance {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    globalDensitySolver G ha degrees hd solve hs = .empty ∨
    (∃ (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p),
      globalDensitySolver G ha degrees hd solve hs = (candidateFromAdmissible G p.1 p.2
        (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1).result) ∨
    (∃ j c, solvedBranchCandidate G ha solve hs j = some c ∧
      globalDensitySolver G ha degrees hd solve hs = c.result) ∨
    (∃ c, solvedH2Candidate G degrees hd = some c ∧
      globalDensitySolver G ha degrees hd solve hs = c.result) := by
  unfold globalDensitySolver
  split
  · exact Or.inl rfl
  · rename_i p hp
    rcases finish_from_initial_provenance G ha degrees hd solve hs p hp with hb | hb | hh
    · exact Or.inr (Or.inl ⟨p, hp, congrArg DensityCandidate.result hb⟩)
    · obtain ⟨j, c, hc, he⟩ := hb
      exact Or.inr (Or.inr (Or.inl ⟨j, c, hc, congrArg DensityCandidate.result he⟩))
    · obtain ⟨c, hc, he⟩ := hh
      exact Or.inr (Or.inr (Or.inr ⟨c, hc, congrArg DensityCandidate.result he⟩))

/-- If the actual selected origin is L1, its first-edge count identity appears
unchanged in the final result's compact witness. -/
theorem global_low1_return_first_eligible {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (c : DensityCandidate G) (hc : solvedBranchCandidate G ha solve hs .low1 = some c)
    (hr : globalDensitySolver G ha degrees hd solve hs = c.result) :
    ∃ before e after, G.support = before ++ e :: after ∧
      (∀ d ∈ before, edgeCrosses c.shore d = false) ∧ edgeCrosses c.shore e = true ∧
      densityResultWitness (globalDensitySolver G ha degrees hd solve hs) =
        some (c.shore, ((e.multiplicity : Int)-1) :: graphIntegerCapacities after c.shore) := by
  obtain ⟨before, e, after, he, hb, hc', hy⟩ := solved_low1_first_eligible G ha solve hs c hc
  refine ⟨before, e, after, he, hb, hc', ?_⟩
  rw [hr]
  change some (c.shore, c.counts) = _
  rw [hy]

theorem global_density_solver_correct {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    DensityResultCorrect (globalDensitySolver G ha degrees hd solve hs) := by
  unfold globalDensitySolver
  split
  · rename_i hempty
    intro U ys hy
    exact (initial_unit_witness_from_degrees_empty_iff G ha degrees hd).1 hempty ⟨U, ys, hy⟩
  · rename_i p hp
    change ∀ U ys, CompactAdmissible G U ys →
      compactPairDensity G U ys ≤ (finishFromInitial G ha degrees hd solve hs p hp).score
    rw [finish_from_initial_value]
    exact globalDensity_dominates G

theorem global_density_solver_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    densityFractionValue (densityResultFraction (globalDensitySolver G ha degrees hd solve hs)) = globalDensity G := by
  rw [(global_density_solver_preserves G ha degrees hd solve hs).1]
  exact Paper2.global_density_solver_value G ha degrees hd solve hs

theorem global_density_solver_empty_iff {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    densityResultReportsEmpty (globalDensitySolver G ha degrees hd solve hs) = true ↔
      ¬ ∃ U ys, CompactAdmissible G U ys := by
  rw [(global_density_solver_preserves G ha degrees hd solve hs).2.1]
  exact Paper2.global_density_solver_empty_iff G ha degrees hd solve hs

theorem global_density_solver_attains {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U ys, densityResultWitness (globalDensitySolver G ha degrees hd solve hs) = some (U, ys) ∧
      CompactAdmissible G U ys ∧ compactPairDensity G U ys = globalDensity G := by
  have hflag : densityResultReportsEmpty (globalDensitySolver G ha degrees hd solve hs) = false := by
    cases hf : densityResultReportsEmpty (globalDensitySolver G ha degrees hd solve hs) with
    | false => rfl
    | true => exact False.elim ((global_density_solver_empty_iff G ha degrees hd solve hs).1 hf hne)
  obtain ⟨U, ys, hw, hy, hv⟩ := density_result_nonempty_has_witness
    (globalDensitySolver G ha degrees hd solve hs) hflag
  exact ⟨U, ys, hw, hy, hv.symm.trans (global_density_solver_value G ha degrees hd solve hs)⟩

theorem global_density_solver_literal {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    LiteralDensityResult (globalDensitySolver G ha degrees hd solve hs) := by
  unfold globalDensitySolver
  split
  · exact True.intro
  · rename_i p hp
    exact candidate_result_literal _ (finish_from_initial_literal G ha degrees hd solve hs p hp)

def executableDensitySolver {n : Nat} (G : CompactInstance n) (ha : Active G) : DensityResult G :=
  globalDensitySolver G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

theorem executable_density_solver_preserves {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityResultFraction (executableDensitySolver G ha) =
      densityResultFraction (Paper2.executableDensitySolver G ha) ∧
    densityResultReportsEmpty (executableDensitySolver G ha) =
      densityResultReportsEmpty (Paper2.executableDensitySolver G ha) ∧
    (densityResultWitness (executableDensitySolver G ha)).map Prod.fst =
      (densityResultWitness (Paper2.executableDensitySolver G ha)).map Prod.fst :=
  global_density_solver_preserves G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

theorem executable_density_solver_correct {n : Nat} (G : CompactInstance n) (ha : Active G) :
    DensityResultCorrect (executableDensitySolver G ha) :=
  global_density_solver_correct G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

theorem executable_density_solver_value {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (densityResultFraction (executableDensitySolver G ha)) = globalDensity G :=
  global_density_solver_value G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

theorem executable_density_solver_empty_iff {n : Nat} (G : CompactInstance n) (ha : Active G) :
    densityResultReportsEmpty (executableDensitySolver G ha) = true ↔
      ¬ ∃ U ys, CompactAdmissible G U ys :=
  global_density_solver_empty_iff G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

theorem executable_density_solver_literal {n : Nat} (G : CompactInstance n) (ha : Active G) :
    LiteralDensityResult (executableDensitySolver G ha) :=
  global_density_solver_literal G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

/-- Literal output and complete compact payload retain the old input-bit bound
although the corrected L1 coordinates need not equal the predecessor's list. -/
theorem executable_density_solver_output_bits {n : Nat} (G : CompactInstance n) (ha : Active G) :
    magnitudeBitLength (densityResultFraction (executableDensitySolver G ha)).numerator ≤
      multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (densityResultFraction (executableDensitySolver G ha)).denominator ≤
      multiplicityInputBits G.support+2 ∧
    densityResultPayloadBits (executableDensitySolver G ha) ≤
      n+3*multiplicityInputBits G.support+4 := by
  have hl := executable_density_solver_literal G ha
  have hb := literal_result_bit_bounds G ha _ hl
  exact ⟨hb.1, hb.2, literal_result_payload_bit_bound G ha _ hl⟩

end FirstEndpointGlobal
end Paper2
