import Paper2.ExecutableDensitySolver
import Paper2.OutputBitBounds

/-!
Literal-output preservation through the actual global solver, followed by its
explicit binary bounds. Equality of rational values alone is deliberately not
used as a size invariant: arbitrary rescalings could violate that claim.
-/

namespace Paper2

def LiteralCandidate {n : Nat} {G : CompactInstance n} (candidate : DensityCandidate G) : Prop :=
  candidate.value = fractionFromAdmissible G candidate.shore candidate.counts candidate.admissible

theorem candidate_from_admissible_literal {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    LiteralCandidate (candidateFromAdmissible G U ys hy) := rfl

theorem choose_candidate_literal {n : Nat} {G : CompactInstance n}
    (current next : DensityCandidate G) (hc : LiteralCandidate current) (hn : LiteralCandidate next) :
    LiteralCandidate (chooseCandidate current next) := by
  rcases choose_candidate_is_input current next with h | h
  · rw [h]; exact hc
  · rw [h]; exact hn

theorem select_candidates_literal {n : Nat} {G : CompactInstance n}
    (base : DensityCandidate G) (candidates : List (DensityCandidate G))
    (hb : LiteralCandidate base) (hc : ∀ c ∈ candidates, LiteralCandidate c) :
    LiteralCandidate (selectCandidates base candidates) := by
  rcases select_candidates_is_input base candidates with h | h
  · rw [h]; exact hb
  · exact hc _ h

theorem solved_branch_candidate_literal {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) (candidate : DensityCandidate G)
    (h : solvedBranchCandidate G ha solve hs j = some candidate) : LiteralCandidate candidate := by
  unfold solvedBranchCandidate at h
  split at h
  · contradiction
  · cases h
    exact candidate_from_admissible_literal _ _ _ _

theorem solved_branch_candidates_literal {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    ∀ candidate ∈ solvedBranchCandidates G ha solve hs, LiteralCandidate candidate := by
  intro candidate h
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp h
  exact solved_branch_candidate_literal G ha solve hs j candidate hj

theorem solved_h2_candidate_literal {n : Nat} (G : CompactInstance n)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (candidate : DensityCandidate G) (h : solvedH2Candidate G degrees hd = some candidate) :
    LiteralCandidate candidate := by
  unfold solvedH2Candidate at h
  split at h
  · contradiction
  · cases h
    exact candidate_from_admissible_literal _ _ _ _

theorem completed_candidates_literal {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    ∀ candidate ∈ completedCandidates G ha degrees hd solve hs, LiteralCandidate candidate := by
  intro candidate h
  rcases List.mem_append.mp h with hb | hh
  · exact solved_branch_candidates_literal G ha solve hs candidate hb
  · cases ho : solvedH2Candidate G degrees hd with
    | none => simp [ho] at hh
    | some c =>
      have he : candidate = c := by simpa [ho] using hh
      subst candidate
      exact solved_h2_candidate_literal G degrees hd c ho

theorem finish_from_initial_literal {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) :
    LiteralCandidate (finishFromInitial G ha degrees hd solve hs p hp) := by
  apply select_candidates_literal
  · exact candidate_from_admissible_literal _ _ _ _
  · exact completed_candidates_literal G ha degrees hd solve hs

def LiteralDensityResult {n : Nat} {G : CompactInstance n} (result : DensityResult G) : Prop :=
  match result with
  | .empty => True
  | .attained value U ys hy _ => value = fractionFromAdmissible G U ys hy

theorem candidate_result_literal {n : Nat} {G : CompactInstance n} (candidate : DensityCandidate G)
    (h : LiteralCandidate candidate) : LiteralDensityResult candidate.result := h

theorem global_density_solver_literal {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    LiteralDensityResult (globalDensitySolver G ha degrees hd solve hs) := by
  unfold globalDensitySolver
  split
  · exact True.intro
  · rename_i p hp
    exact candidate_result_literal _ (finish_from_initial_literal G ha degrees hd solve hs p hp)

/-- No branch solver contract or rescaling assumption remains at the executable entry point. -/
theorem executable_density_solver_literal {n : Nat} (G : CompactInstance n) (ha : Active G) :
    LiteralDensityResult (executableDensitySolver G ha) :=
  global_density_solver_literal G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (executableBranchSolver G ha) (executable_branch_solver_contract G ha)

theorem literal_candidate_bit_bounds {n : Nat} (G : CompactInstance n) (ha : Active G)
    (candidate : DensityCandidate G) (h : LiteralCandidate candidate) :
    magnitudeBitLength candidate.value.numerator ≤ multiplicityInputBits G.support+2 ∧
    magnitudeBitLength candidate.value.denominator ≤ multiplicityInputBits G.support+2 := by
  rw [h]
  exact admissible_output_bit_bounds G ha candidate.shore candidate.counts candidate.admissible

theorem literal_result_bit_bounds {n : Nat} (G : CompactInstance n) (ha : Active G)
    (result : DensityResult G) (h : LiteralDensityResult result) :
    magnitudeBitLength (densityResultFraction result).numerator ≤ multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (densityResultFraction result).denominator ≤ multiplicityInputBits G.support+2 := by
  cases result with
  | empty =>
    change magnitudeBitLength zeroDensityFraction.numerator ≤ _ ∧
      magnitudeBitLength zeroDensityFraction.denominator ≤ _
    rw [empty_output_bit_bounds.1,empty_output_bit_bounds.2]
    omega
  | attained value U ys hy hv =>
    change value = fractionFromAdmissible G U ys hy at h
    change magnitudeBitLength value.numerator ≤ _ ∧ magnitudeBitLength value.denominator ≤ _
    rw [h]
    exact admissible_output_bit_bounds G ha U ys hy

/-- The payload comprises the two integer magnitudes and, when present, the
shore's n-bit bitmap and its boundary-count magnitudes. A separate status bit
can be included by adding one to this definition and its bound. -/
def densityResultPayloadBits {n : Nat} {G : CompactInstance n} (result : DensityResult G) : Nat :=
  match result with
  | .empty => magnitudeBitLength zeroDensityFraction.numerator +
      magnitudeBitLength zeroDensityFraction.denominator
  | .attained value _ ys _ _ => n+(ys.map magnitudeBitLength).sum+
      magnitudeBitLength value.numerator+magnitudeBitLength value.denominator

theorem literal_result_payload_bit_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (result : DensityResult G) (h : LiteralDensityResult result) :
    densityResultPayloadBits result ≤ n+3*multiplicityInputBits G.support+4 := by
  cases result with
  | empty =>
    change magnitudeBitLength zeroDensityFraction.numerator+
      magnitudeBitLength zeroDensityFraction.denominator ≤ _
    rw [empty_output_bit_bounds.1,empty_output_bit_bounds.2]
    omega
  | attained value U ys hy hv =>
    change value = fractionFromAdmissible G U ys hy at h
    change n+(ys.map magnitudeBitLength).sum+magnitudeBitLength value.numerator+
      magnitudeBitLength value.denominator ≤ _
    rw [h]
    exact compact_output_encoding_bit_bound G ha U ys hy

/-- Actual top-level integers and complete compact witness payload have explicit
input-bit bounds, without assuming that an arbitrary equivalent fraction is small. -/
theorem executable_density_solver_output_bit_bounds {n : Nat} (G : CompactInstance n)
    (ha : Active G) :
    magnitudeBitLength (densityResultFraction (executableDensitySolver G ha)).numerator ≤
      multiplicityInputBits G.support+2 ∧
    magnitudeBitLength (densityResultFraction (executableDensitySolver G ha)).denominator ≤
      multiplicityInputBits G.support+2 ∧
    densityResultPayloadBits (executableDensitySolver G ha) ≤ n+3*multiplicityInputBits G.support+4 := by
  have hl := executable_density_solver_literal G ha
  have hb := literal_result_bit_bounds G ha _ hl
  exact ⟨hb.1,hb.2,literal_result_payload_bit_bound G ha _ hl⟩

theorem literal_candidate_comparison_bits {n : Nat} (G : CompactInstance n) (ha : Active G)
    (current next : DensityCandidate G) (hc : LiteralCandidate current) (hn : LiteralCandidate next) :
    signedBitLength (current.value.numerator*next.value.denominator) ≤
      2*multiplicityInputBits G.support+4 ∧
    signedBitLength (next.value.numerator*current.value.denominator) ≤
      2*multiplicityInputBits G.support+4 := by
  rw [hc,hn]
  exact admissible_fraction_comparison_product_bits G ha current.shore next.shore
    current.counts next.counts current.admissible next.admissible

/-- The two integer operands of each actual strict comparison in the global fold. -/
def candidateComparisonProducts {n : Nat} {G : CompactInstance n} :
    DensityCandidate G → List (DensityCandidate G) → List Int
  | _, [] => []
  | current, next :: rest =>
    [current.value.numerator*next.value.denominator,
      next.value.numerator*current.value.denominator] ++
      candidateComparisonProducts (chooseCandidate current next) rest

theorem candidate_comparison_products_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (current : DensityCandidate G) (candidates : List (DensityCandidate G))
    (hc : LiteralCandidate current) (hcs : ∀ c ∈ candidates, LiteralCandidate c) :
    ∀ z ∈ candidateComparisonProducts current candidates,
      signedBitLength z ≤ 2*multiplicityInputBits G.support+4 := by
  induction candidates generalizing current with
  | nil => simp [candidateComparisonProducts]
  | cons next rest ih =>
    have hn := hcs next (by simp)
    have hpair := literal_candidate_comparison_bits G ha current next hc hn
    have htail := ih (chooseCandidate current next) (choose_candidate_literal current next hc hn)
      (fun c hc => hcs c (by simp [hc]))
    intro z hz
    simp only [candidateComparisonProducts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with (rfl | rfl) | hz
    · exact hpair.1
    · exact hpair.2
    · exact htail z hz

def finishComparisonProducts {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) : List Int :=
  candidateComparisonProducts (candidateFromAdmissible G p.1 p.2
    (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1)
    (completedCandidates G ha degrees hd solve hs)

theorem finish_comparison_products_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) :
    ∀ z ∈ finishComparisonProducts G ha degrees hd solve hs p hp,
      signedBitLength z ≤ 2*multiplicityInputBits G.support+4 :=
  candidate_comparison_products_bit_bound G ha _ _ (candidate_from_admissible_literal _ _ _ _)
    (completed_candidates_literal G ha degrees hd solve hs)

def executableComparisonProducts {n : Nat} (G : CompactInstance n) (ha : Active G) : List Int :=
  let degrees := degreeRead (degreeVector G)
  match h : initialUnitWitnessFromDegrees G degrees with
  | none => []
  | some p => finishComparisonProducts G ha degrees (degree_vector_correct G)
      (executableBranchSolver G ha) (executable_branch_solver_contract G ha) p h

/-- Every integer product actually evaluated by the top global candidate fold
has this input-bit bound. The empty-input path has no candidate comparisons. -/
theorem executable_comparison_products_bit_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) : ∀ z ∈ executableComparisonProducts G ha,
      signedBitLength z ≤ 2*multiplicityInputBits G.support+4 := by
  intro z hz
  unfold executableComparisonProducts at hz
  dsimp only at hz
  split at hz
  · simp at hz
  · rename_i p hp
    exact finish_comparison_products_bit_bound G ha (degreeRead (degreeVector G))
      (degree_vector_correct G) (executableBranchSolver G ha)
      (executable_branch_solver_contract G ha) p hp z hz

end Paper2
