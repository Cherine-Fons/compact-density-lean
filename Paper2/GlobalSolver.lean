import Paper2.GlobalBranchReduction
import Paper2.OutputContract
import Paper2.CachedUnitWitness
import Paper2.H2Witness

/-!
Executable global assembly from exact branch solvers. The branch optimizer
contract is explicit and must be discharged by the supplied solver. All global
candidate comparisons use stored integer cross products, with strict update
on improvement; no rational normalization or gcd occurs in this code.
-/

namespace Paper2

structure BranchSolverCorrect {n : Nat} (G : CompactInstance n)
    (solve : DensityBranch → Option (Shore n)) : Prop where
  none_iff : ∀ j, solve j = none ↔ ¬ ∃ U, BranchDomain G j U
  some_minimizes : ∀ j U, solve j = some U → BranchDomain G j U ∧
    ∀ V, BranchDomain G j V → branchRatio G j U ≤ branchRatio G j V

/-- An admissible witness with its stored unreduced integer value. -/
structure DensityCandidate {n : Nat} (G : CompactInstance n) where
  shore : Shore n
  counts : List Int
  admissible : CompactAdmissible G shore counts
  value : DensityFraction
  represents : densityFractionValue value = compactPairDensity G shore counts

def candidateFromAdmissible {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (h : CompactAdmissible G U ys) : DensityCandidate G :=
  ⟨U, ys, h, fractionFromAdmissible G U ys h, fraction_from_admissible_value G U ys h⟩

def DensityCandidate.score {n : Nat} {G : CompactInstance n} (candidate : DensityCandidate G) : Rat :=
  densityFractionValue candidate.value

def DensityCandidate.result {n : Nat} {G : CompactInstance n} (candidate : DensityCandidate G) : DensityResult G :=
  .attained candidate.value candidate.shore candidate.counts candidate.admissible candidate.represents

/-- Compare exact unreduced fractions by two integer products and one strict
comparison. Equality preserves the already selected witness. -/
def chooseCandidate {n : Nat} {G : CompactInstance n}
    (current next : DensityCandidate G) : DensityCandidate G :=
  if current.value.numerator * next.value.denominator < next.value.numerator * current.value.denominator
  then next else current

theorem choose_candidate_is_input {n : Nat} {G : CompactInstance n}
    (current next : DensityCandidate G) : chooseCandidate current next = current ∨ chooseCandidate current next = next := by
  unfold chooseCandidate
  split <;> simp

theorem choose_candidate_dominates {n : Nat} {G : CompactInstance n}
    (current next : DensityCandidate G) :
    current.score ≤ (chooseCandidate current next).score ∧ next.score ≤ (chooseCandidate current next).score := by
  unfold chooseCandidate
  split
  · rename_i h
    refine ⟨?_, Rat.le_refl⟩
    change densityFractionValue current.value ≤ densityFractionValue next.value
    exact (positive_fractions_le_iff _ _ _ _ current.value.denominator_pos next.value.denominator_pos).2
      (Int.le_of_lt h)
  · rename_i h
    refine ⟨Rat.le_refl, ?_⟩
    change densityFractionValue next.value ≤ densityFractionValue current.value
    apply (positive_fractions_le_iff _ _ _ _ next.value.denominator_pos current.value.denominator_pos).2
    omega

def selectCandidates {n : Nat} {G : CompactInstance n} :
    DensityCandidate G → List (DensityCandidate G) → DensityCandidate G
  | current, [] => current
  | current, next :: rest => selectCandidates (chooseCandidate current next) rest

theorem select_candidates_dominates {n : Nat} {G : CompactInstance n}
    (base : DensityCandidate G) (candidates : List (DensityCandidate G)) :
    base.score ≤ (selectCandidates base candidates).score ∧
      ∀ c ∈ candidates, c.score ≤ (selectCandidates base candidates).score := by
  induction candidates generalizing base with
  | nil => exact ⟨Rat.le_refl, by simp⟩
  | cons next rest ih =>
    have hc := choose_candidate_dominates base next
    have ht := ih (chooseCandidate base next)
    refine ⟨Rat.le_trans hc.1 ht.1, ?_⟩
    intro c hm
    rcases List.mem_cons.mp hm with heq | hm
    · subst c; exact Rat.le_trans hc.2 ht.1
    · exact ht.2 c hm

theorem select_candidates_is_input {n : Nat} {G : CompactInstance n}
    (base : DensityCandidate G) (candidates : List (DensityCandidate G)) :
    selectCandidates base candidates = base ∨ selectCandidates base candidates ∈ candidates := by
  induction candidates generalizing base with
  | nil => exact Or.inl rfl
  | cons next rest ih =>
    rcases ih (chooseCandidate base next) with hfirst | hrest
    · rcases choose_candidate_is_input base next with hb | hn
      · exact Or.inl (hfirst.trans hb)
      · exact Or.inr (List.mem_cons.mpr (Or.inl (hfirst.trans hn)))
    · exact Or.inr (List.mem_cons.mpr (Or.inr hrest))

def densityBranches : List DensityBranch := [.low0, .low1, .high0, .high1]

@[simp] theorem mem_density_branches (j : DensityBranch) : j ∈ densityBranches := by
  cases j <;> simp [densityBranches]

/-- Any branch minimizer satisfying the explicit contract has the semantic branch maximum. -/
theorem branch_solver_original_maximum {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) (U : Shore n) (hU : solve j = some U) :
    branchOriginalValue G j U = branchMaximum G j := by
  obtain ⟨hmem, hmin⟩ := hs.some_minimizes j U hU
  have hmax := (branch_minimizer_iff_maximizer G ha j U hmem).1 hmin
  obtain ⟨V, hV, hv, hbound⟩ := branch_maximum_attained G ha j ⟨U, hmem⟩
  apply Rat.le_antisymm
  · exact hbound U hmem
  · rw [← hv]
    exact hmax V hV

/-- Actual reconstruction of a successful branch's compact endpoint witness. -/
def solvedBranchCandidate {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) : Option (DensityCandidate G) :=
  match h : solve j with
  | none => none
  | some U => some (candidateFromAdmissible G U (branchWitnessCounts G j U)
      (branch_witness_admissible G ha j U (hs.some_minimizes j U h).1).1)

def solvedBranchCandidates {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    List (DensityCandidate G) := densityBranches.filterMap (solvedBranchCandidate G ha solve hs)

theorem solved_branch_candidate_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) (candidate : DensityCandidate G)
    (h : solvedBranchCandidate G ha solve hs j = some candidate) :
    candidate.score = branchMaximum G j := by
  unfold solvedBranchCandidate at h
  split at h
  · contradiction
  · rename_i U hU
    cases h
    change compactPairDensity G U (branchWitnessCounts G j U) = branchMaximum G j
    rw [branch_witness_value G ha j U (hs.some_minimizes j U hU).1]
    exact branch_solver_original_maximum G ha solve hs j U hU

theorem nonempty_branch_candidate {n : Nat} (G : CompactInstance n) (ha : Active G)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (j : DensityBranch) (hne : ∃ U, BranchDomain G j U) :
    ∃ candidate ∈ solvedBranchCandidates G ha solve hs, candidate.score = branchMaximum G j := by
  cases hU : solve j with
  | none => exact False.elim ((hs.none_iff j).1 hU hne)
  | some U =>
    have hc : ∃ c, solvedBranchCandidate G ha solve hs j = some c := by
      unfold solvedBranchCandidate
      split
      · rename_i hn
        rw [hU] at hn
        contradiction
      · exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := hc
    exact ⟨c, List.mem_filterMap.mpr ⟨j, mem_density_branches j, hc⟩,
      solved_branch_candidate_value G ha solve hs j c hc⟩

/-- H2 enters the same integer comparison mechanism as every reconstructed branch. -/
def solvedH2Candidate {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) : Option (DensityCandidate G) :=
  match h : h2WitnessFromDegrees G degrees with
  | none => none
  | some p => some (candidateFromAdmissible G p.1 p.2 (h2_witness_correct G degrees hd p.1 p.2 h).2.1)

theorem nonempty_h2_candidate {n : Nat} (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (hne : ∃ U, H2Shore G U) :
    ∃ candidate, solvedH2Candidate G degrees hd = some candidate ∧ candidate.score = 2 := by
  unfold solvedH2Candidate
  split
  · rename_i hn
    exact False.elim ((h2_witness_none_iff G degrees hd).1 hn hne)
  · rename_i p hp
    refine ⟨_, rfl, ?_⟩
    exact (h2_witness_correct G degrees hd p.1 p.2 hp).2.2.2

def completedCandidates {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    List (DensityCandidate G) :=
  solvedBranchCandidates G ha solve hs ++ (solvedH2Candidate G degrees hd).toList


/-- At most four branch candidates and one H2 candidate enter global comparison. -/
theorem completed_candidates_length {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    (completedCandidates G ha degrees hd solve hs).length ≤ 5 := by
  have hb := List.length_filterMap_le (solvedBranchCandidate G ha solve hs) densityBranches
  have hl : densityBranches.length = 4 := rfl
  unfold completedCandidates solvedBranchCandidates
  rw [List.length_append]
  cases solvedH2Candidate G degrees hd <;> simp only [Option.toList, List.length_nil, List.length_cons] <;> omega

/-- Complete the baseline with all four exact branch witnesses and H2, preserving
baseline and earlier-candidate ties by strict cross-product update. -/
def finishFromInitial {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) : DensityCandidate G :=
  selectCandidates (candidateFromAdmissible G p.1 p.2
    (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1)
    (completedCandidates G ha degrees hd solve hs)

/-- The executable finite comparison attains the global density. Its completeness
comes from the proved endpoint/branch reduction, not a candidate optimality axiom. -/
theorem finish_from_initial_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (p : CompactPair n) (hp : initialUnitWitnessFromDegrees G degrees = some p) :
    (finishFromInitial G ha degrees hd solve hs p hp).score = globalDensity G := by
  let best := finishFromInitial G ha degrees hd solve hs p hp
  have hdom := select_candidates_dominates
    (candidateFromAdmissible G p.1 p.2 (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1)
    (completedCandidates G ha degrees hd solve hs)
  change compactPairDensity G p.1 p.2 ≤ best.score ∧
    (∀ c ∈ completedCandidates G ha degrees hd solve hs, c.score ≤ best.score) at hdom
  apply Rat.le_antisymm
  · change best.score ≤ globalDensity G
    rw [DensityCandidate.score, best.represents]
    exact globalDensity_dominates G best.shore best.counts best.admissible
  · have hinit : initialUnitWitness G = some p := by
      rw [← initial_unit_witness_from_degrees_eq G degrees hd]
      exact hp
    rcases global_density_initial_branch_reduction G ha p.1 p.2 hinit with hbase | hbranch | hh2
    · rw [hbase]
      exact hdom.1
    · obtain ⟨j, hne, hvalue⟩ := hbranch
      obtain ⟨candidate, hmem, hc⟩ := nonempty_branch_candidate G ha solve hs j hne
      rw [hvalue, ← hc]
      exact hdom.2 candidate (List.mem_append.mpr (Or.inl hmem))
    · obtain ⟨U, ys, hy, hcap, hb, _, _, hvalue⟩ := hh2
      have hne : ∃ U, H2Shore G U := ⟨U, hy.1, hcap, hb⟩
      obtain ⟨candidate, hsome, hc⟩ := nonempty_h2_candidate G degrees hd hne
      rw [hvalue, ← hc]
      apply hdom.2 candidate
      apply List.mem_append.mpr
      exact Or.inr (by simp [hsome])

/-- Global executable assembly with an explicit exact branch-solver contract.
The empty branch returns (0,1); a nonempty branch returns its selected compact
witness and directly evaluated unreduced N,D. -/
def globalDensitySolver {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) : DensityResult G :=
  match h : initialUnitWitnessFromDegrees G degrees with
  | none => .empty
  | some p => (finishFromInitial G ha degrees hd solve hs p h).result

/-- Full mathematical output correctness of global assembly. The only remaining
solver premise in this general theorem is the stated per-branch contract. -/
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

/-- The reported integer fraction represents the global density in both cases. -/
theorem global_density_solver_value {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    densityFractionValue (densityResultFraction (globalDensitySolver G ha degrees hd solve hs)) = globalDensity G := by
  unfold globalDensitySolver
  split
  · rename_i hempty
    have hnone := (initial_unit_witness_from_degrees_empty_iff G ha degrees hd).1 hempty
    change densityFractionValue zeroDensityFraction = globalDensity G
    rw [zero_density_fraction_value, globalDensity_of_empty G hnone]
  · rename_i p hp
    exact finish_from_initial_value G ha degrees hd solve hs p hp

/-- Exact emptiness flag; an incorrect empty report cannot pass through assembly. -/
theorem global_density_solver_empty_iff {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve) :
    densityResultReportsEmpty (globalDensitySolver G ha degrees hd solve hs) = true ↔
      ¬ ∃ U ys, CompactAdmissible G U ys := by
  unfold globalDensitySolver
  split
  · rename_i hempty
    exact ⟨fun _ => (initial_unit_witness_from_degrees_empty_iff G ha degrees hd).1 hempty, fun _ => rfl⟩
  · rename_i p hp
    have had := (initial_unit_witness_from_degrees_correct G ha degrees hd p.1 p.2 hp).1
    constructor
    · intro hflag
      simp [DensityCandidate.result, densityResultReportsEmpty] at hflag
    · intro hnone
      exact False.elim (hnone ⟨p.1, p.2, had⟩)

/-- The required empty output is literally numerator zero, denominator one, true
empty flag, and no witness. -/
theorem global_density_solver_empty_output {n : Nat} (G : CompactInstance n) (ha : Active G)
    (degrees : Fin n → Nat) (hd : ∀ v, degrees v = vertexDegree G.support v)
    (solve : DensityBranch → Option (Shore n)) (hs : BranchSolverCorrect G solve)
    (hempty : ¬ ∃ U ys, CompactAdmissible G U ys) :
    (densityResultFraction (globalDensitySolver G ha degrees hd solve hs)).numerator = 0 ∧
    (densityResultFraction (globalDensitySolver G ha degrees hd solve hs)).denominator = 1 ∧
    densityResultReportsEmpty (globalDensitySolver G ha degrees hd solve hs) = true ∧
    densityResultWitness (globalDensitySolver G ha degrees hd solve hs) = none := by
  have hinit := (initial_unit_witness_from_degrees_empty_iff G ha degrees hd).2 hempty
  unfold globalDensitySolver
  split
  · exact density_result_empty_output G
  · rename_i p hp
    rw [hinit] at hp
    contradiction

/-- Every nonempty output contains an admissible maximizer in compact coordinates. -/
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

end Paper2
