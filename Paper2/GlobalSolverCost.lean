import Paper2.ExecutableDensitySolver
import Paper2.H2WitnessCost
import Paper2.OracleScalarCost

/-!
Primitive RAM accounting for global compact-witness reconstruction and selection.
Every support/vertex/list scan is explicit. Branch shores carry their measured
lookup routines: a lifted shore is not treated as a unit-time oracle. The only
unit-time shore predicates used by the assembler are the previously implemented
singleton / first-three initial witness plans and the singleton H2 plan.

The counted implementation refines GlobalSolver exactly. Counter arithmetic and
proof terms are ghost bookkeeping; operations count RAM scalar instructions,
not Lean evaluation time or bit operations. Concrete branch-cost specialization
is supplied separately by the counted residual/iteration implementation.
-/

namespace Paper2
namespace GlobalCost

open UnitCost OracleRAM

/-- Actual internal-support scan with both measured endpoint queries. -/
def internal (U : CountedShore n) : List (SupportEdge n) → Counted Nat
  | [] => ⟨0, 1⟩
  | e :: es =>
      let a := U e.u
      let b := U e.v
      let rest := internal U es
      ⟨(if a.1 && b.1 then e.multiplicity else 0) + rest.value,
       a.2 + b.2 + rest.operations + 8⟩

@[simp] theorem internal_value (U : CountedShore n) (es : List (SupportEdge n)) :
    (internal U es).value = internalMultiplicity es (shoreValue U) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [internal, internalMultiplicity, edgeInternalCount, edgeIsInternal, shoreValue, ih]

theorem internal_operations (U : CountedShore n) (es : List (SupportEdge n))
    (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (internal U es).operations ≤ es.length * (2*D+8) + 1 := by
  induction es with
  | nil => simp [internal]
  | cons e es ih =>
    have hu := hU e.u
    have hv := hU e.v
    simp only [internal, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Actual boundary-coordinate list construction. The fixed charge covers
record reads, xor, list/branch tests, and the optional integer output cons. -/
def boundaryList (U : CountedShore n) : List (SupportEdge n) → Counted (List Int)
  | [] => ⟨[], 1⟩
  | e :: es =>
      let a := U e.u
      let b := U e.v
      let rest := boundaryList U es
      ⟨if xor a.1 b.1 then (e.multiplicity : Int) :: rest.value else rest.value,
       a.2 + b.2 + rest.operations + 8⟩

@[simp] theorem boundary_list_value (U : CountedShore n) (es : List (SupportEdge n)) :
    (boundaryList U es).value = graphIntegerCapacities es (shoreValue U) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases ha : (U e.u).1 <;> cases hb : (U e.v).1 <;>
      simp [boundaryList, graphIntegerCapacities, boundaryCapacities, boundaryEdges,
        edgeCrosses, shoreValue, ha, hb, ih]

theorem boundary_list_length (U : CountedShore n) (es : List (SupportEdge n)) :
    (boundaryList U es).value.length ≤ es.length := by
  rw [boundary_list_value]
  simp only [graphIntegerCapacities, boundaryCapacities, List.length_map]
  exact List.length_filter_le _ _

theorem boundary_list_operations (U : CountedShore n) (es : List (SupportEdge n))
    (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (boundaryList U es).operations ≤ es.length*(2*D+8)+1 := by
  induction es with
  | nil => simp [boundaryList]
  | cons e es ih =>
    have hu := hU e.u
    have hv := hU e.v
    simp only [boundaryList, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def sumCounts : List Int → Counted Int
  | [] => ⟨0, 1⟩
  | y :: ys =>
      let rest := sumCounts ys
      ⟨y + rest.value, rest.operations + 3⟩

@[simp] theorem sum_counts_value (ys : List Int) : (sumCounts ys).value = ys.sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [sumCounts, ih]

@[simp] theorem sum_counts_operations (ys : List Int) :
    (sumCounts ys).operations = 3*ys.length+1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [sumCounts, ih]; omega

/-- Endpoint total in the selected branch. Boundary sums are scanned only in
the two low branches; constants and the one subtraction are charged. -/
def endpoint (G : CompactInstance n) (j : DensityBranch) (U : CountedShore n) : Counted Int :=
  match j with
  | .low0 => let b := boundaryCounted U G.support; ⟨b.1, b.2+1⟩
  | .low1 => let b := boundaryCounted U G.support; ⟨(b.1 : Int)-1, b.2+2⟩
  | .high0 => ⟨0, 1⟩
  | .high1 => ⟨1, 1⟩

@[simp] theorem endpoint_value (G : CompactInstance n) (j : DensityBranch) (U : CountedShore n) :
    (endpoint G j U).value = branchSelectedTotal G j (shoreValue U) := by
  cases j <;> simp [endpoint, branchSelectedTotal, branchB, boundary_counted_value]

theorem endpoint_operations (G : CompactInstance n) (j : DensityBranch) (U : CountedShore n)
    (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (endpoint G j U).operations ≤ G.support.length*(2*D+8)+3 := by
  have hb := boundary_counted_bound U G.support D hU
  cases j <;> simp only [endpoint] <;> omega

/-- Actual compact endpoint allocation, including both conversions and greedy
count construction. No parallel-copy array is present. -/
def branchCounts (G : CompactInstance n) (j : DensityBranch) (U : CountedShore n) : Counted (List Int) :=
  let qs := boundaryList U G.support
  let t := endpoint G j U
  let ys := H2Cost.allocate qs.value t.value
  ⟨ys.value, qs.operations + t.operations + ys.operations⟩

@[simp] theorem branch_counts_value (G : CompactInstance n) (j : DensityBranch) (U : CountedShore n) :
    (branchCounts G j U).value = branchWitnessCounts G j (shoreValue U) := by
  simp [branchCounts, branchWitnessCounts]

theorem branch_counts_operations (G : CompactInstance n) (j : DensityBranch) (U : CountedShore n)
    (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (branchCounts G j U).operations ≤ G.support.length*(4*D+25)+8 := by
  have hq := boundary_list_operations U G.support D hU
  have ht := endpoint_operations G j U D hU
  have hl := boundary_list_length U G.support
  have ha := H2Cost.allocate_operations (boundaryList U G.support).value (endpoint G j U).value
  simp only [branchCounts]
  simp only [Nat.mul_add, Nat.mul_left_comm G.support.length] at *
  omega

/-- Direct unreduced integer N,D evaluation; the two displayed count sums are
both charged, including if a compiler elects not to share them. -/
def fraction (G : CompactInstance n) (U : CountedShore n) (ys : List Int)
    (h : CompactAdmissible G (shoreValue U) ys) : Counted DensityFraction :=
  let a := internal U G.support
  let s := selectedSumCounted U (fun v => (G.capacity v, 1)) (List.finRange n)
  let t := sumCounts ys
  let t' := sumCounts ys
  let num := 2*((a.value : Int)+t.value)
  let den := (s.1 : Int)+t'.value-1
  let hn : 0 ≤ num := by
    simpa [num, a, t] using admissible_numerator_nonneg G (shoreValue U) ys h
  let hd : 0 < den := by
    simpa [den, s, t', selected_sum_counted_value, shoreCapacity, selectedVertices]
      using admissible_denominator_pos G (shoreValue U) ys h
  ⟨⟨num, den, hn, hd⟩, a.operations+s.2+t.operations+t'.operations+10⟩

@[simp] theorem fraction_value (G : CompactInstance n) (U : CountedShore n) (ys : List Int)
    (h : CompactAdmissible G (shoreValue U) ys) :
    (fraction G U ys h).value = fractionFromAdmissible G (shoreValue U) ys h := by
  simp only [fraction, internal_value, selected_sum_counted_value, sum_counts_value,
    fractionFromAdmissible, shoreCapacity, selectedVertices]

theorem fraction_operations (G : CompactInstance n) (U : CountedShore n) (ys : List Int)
    (h : CompactAdmissible G (shoreValue U) ys) (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (fraction G U ys h).operations ≤ n*(D+7)+G.support.length*(2*D+14)+14 := by
  have hi := internal_operations U G.support D hU
  have hs := selected_sum_counted_bound U (fun v => (G.capacity v, 1)) (List.finRange n)
    D 1 hU (fun _ => Nat.le_refl _)
  have hl : ys.length ≤ G.support.length := by
    rw [graph_integer_boundary_counts_length h.2.1]
    exact List.length_filter_le _ _
  simp only [List.length_finRange] at hs
  simp only [fraction, sum_counts_operations]
  simp only [Nat.mul_add] at *
  omega

def candidate (G : CompactInstance n) (U : CountedShore n) (ys : List Int)
    (h : CompactAdmissible G (shoreValue U) ys) : Counted (DensityCandidate G) :=
  let value := fraction G U ys h
  let rep : densityFractionValue value.value = compactPairDensity G (shoreValue U) ys := by
    rw [fraction_value]
    exact fraction_from_admissible_value G (shoreValue U) ys h
  ⟨⟨shoreValue U, ys, h, value.value, rep⟩, value.operations+1⟩

@[simp] theorem candidate_value (G : CompactInstance n) (U : CountedShore n) (ys : List Int)
    (h : CompactAdmissible G (shoreValue U) ys) :
    (candidate G U ys h).value = candidateFromAdmissible G (shoreValue U) ys h := by
  simp only [candidate, fraction_value, candidateFromAdmissible]

theorem candidate_operations (G : CompactInstance n) (U : CountedShore n) (ys : List Int)
    (h : CompactAdmissible G (shoreValue U) ys) (D : Nat) (hU : ∀ v, (U v).2 ≤ D) :
    (candidate G U ys h).operations ≤ n*(D+7)+G.support.length*(2*D+14)+15 := by
  have hf := fraction_operations G U ys h D hU
  exact Nat.add_le_add_right hf 1

/-- Four scalar reads, two integer products, one strict comparison and branch. -/
def choose (current next : DensityCandidate G) : Counted (DensityCandidate G) :=
  let a := step current.value.numerator
  let b := step current.value.denominator
  let c := step next.value.numerator
  let d := step next.value.denominator
  let left := step (a.value*d.value)
  let right := step (c.value*b.value)
  let better := step (decide (left.value < right.value))
  ⟨if better.value then next else current,
    a.operations+b.operations+c.operations+d.operations+left.operations+right.operations+better.operations+1⟩

@[simp] theorem choose_value (current next : DensityCandidate G) :
    (choose current next).value = chooseCandidate current next := by
  by_cases h : current.value.numerator * next.value.denominator < next.value.numerator * current.value.denominator <;>
    simp [choose, step, chooseCandidate, h]

@[simp] theorem choose_operations (current next : DensityCandidate G) :
    (choose current next).operations = 8 := rfl

def select : DensityCandidate G → List (DensityCandidate G) → Counted (DensityCandidate G)
  | base, [] => ⟨base, 1⟩
  | base, next :: rest =>
      let picked := choose base next
      let result := select picked.value rest
      ⟨result.value, picked.operations+result.operations+1⟩

@[simp] theorem select_value (base : DensityCandidate G) (cs : List (DensityCandidate G)) :
    (select base cs).value = selectCandidates base cs := by
  induction cs generalizing base with
  | nil => rfl
  | cons next rest ih => simp [select, ih, selectCandidates]

@[simp] theorem select_operations (base : DensityCandidate G) (cs : List (DensityCandidate G)) :
    (select base cs).operations = 9*cs.length+1 := by
  induction cs generalizing base with
  | nil => rfl
  | cons next rest ih => simp [select, ih]; omega


abbrev MeasuredBranchSolver (n : Nat) := DensityBranch → Counted (Option (CountedShore n))

def semanticBranches (solve : MeasuredBranchSolver n) : DensityBranch → Option (Shore n) :=
  fun j => (solve j).value.map shoreValue

/-- One actual branch call, then endpoint reconstruction and integer evaluation. -/
def branchCandidate (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) (j : DensityBranch) :
    Counted (Option (DensityCandidate G)) :=
  let run := solve j
  match hr : run.value with
  | none => ⟨none, run.operations+1⟩
  | some U =>
      let hU := (hs.some_minimizes j (shoreValue U)
        (by simpa only [semanticBranches, Option.map_some] using congrArg (Option.map shoreValue) hr)).1
      let ys := branchCounts G j U
      let hy : CompactAdmissible G (shoreValue U) ys.value := by
        rw [branch_counts_value]
        exact (branch_witness_admissible G ha j (shoreValue U) hU).1
      let result := candidate G U ys.value hy
      ⟨some result.value, run.operations+ys.operations+result.operations+2⟩

@[simp] theorem branch_candidate_value (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (j : DensityBranch) :
    (branchCandidate G ha solve hs j).value = solvedBranchCandidate G ha (semanticBranches solve) hs j := by
  unfold branchCandidate
  dsimp only
  split
  · rename_i hr
    unfold solvedBranchCandidate
    split
    · rfl
    · rename_i V hv
      simp [semanticBranches, hr] at hv
  · rename_i U hr
    unfold solvedBranchCandidate
    split
    · rename_i hv
      simp [semanticBranches, hr] at hv
    · rename_i V hv
      have he : shoreValue U = V := by simpa [semanticBranches, hr] using hv
      subst V
      simp only [candidate_value, branch_counts_value]


def reconstructionBudget (n m D : Nat) : Nat := n*(D+7)+m*(6*D+39)+25

theorem branch_candidate_operations (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (j : DensityBranch) (D : Nat)
    (hquery : ∀ U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (branchCandidate G ha solve hs j).operations ≤
      (solve j).operations + reconstructionBudget n G.support.length D := by
  unfold branchCandidate
  dsimp only
  split
  · simp only [reconstructionBudget]
    omega
  · rename_i U hr
    dsimp only
    have hU := hquery U hr
    have hc := branch_counts_operations G j U D hU
    have hf := candidate_operations G U (branchCounts G j U).value
      (by rw [branch_counts_value]; exact (branch_witness_admissible G ha j (shoreValue U)
        (hs.some_minimizes j (shoreValue U)
          (by simp [semanticBranches, hr])).1).1) D hU
    unfold reconstructionBudget
    simp only [Nat.mul_add, Nat.mul_left_comm G.support.length] at *
    omega

def branchCandidates (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    List DensityBranch → Counted (List (DensityCandidate G))
  | [] => ⟨[], 1⟩
  | j :: js =>
      let current := branchCandidate G ha solve hs j
      let rest := branchCandidates G ha solve hs js
      ⟨match current.value with | none => rest.value | some c => c :: rest.value,
       current.operations+rest.operations+3⟩

@[simp] theorem branch_candidates_value (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (js : List DensityBranch) :
    (branchCandidates G ha solve hs js).value =
      js.filterMap (solvedBranchCandidate G ha (semanticBranches solve) hs) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [branchCandidates, branch_candidate_value, ih, List.filterMap_cons]
    cases solvedBranchCandidate G ha (semanticBranches solve) hs j <;> rfl

theorem branch_candidates_operations (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (js : List DensityBranch) (B D : Nat)
    (hsolve : ∀ j, (solve j).operations ≤ B)
    (hquery : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (branchCandidates G ha solve hs js).operations ≤
      js.length*(B+reconstructionBudget n G.support.length D+3)+1 := by
  induction js with
  | nil => simp [branchCandidates]
  | cons j js ih =>
    have hc := branch_candidate_operations G ha solve hs j D (hquery j)
    have hb := hsolve j
    simp only [branchCandidates, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega


/-- This unit-query wrapper is used only for the actual simple shore plans
returned by the proved unit and H2 constructors below. -/
def simpleQuery (U : Shore n) : CountedShore n := fun v => (U v, 1)

@[simp] theorem simple_query_value (U : Shore n) : shoreValue (simpleQuery U) = U := rfl

@[simp] theorem simple_query_operations (U : Shore n) (v : Fin n) : (simpleQuery U v).2 = 1 := rfl

/-- The unit constructor actually returns a singleton or first-three predicate. -/
theorem initial_witness_shore_plan (G : CompactInstance n) (degrees : Fin n → Nat)
    (p : CompactPair n) (h : (UnitCost.witness G degrees).value = some p) :
    ∃ plan : ShorePlan n, p.1 = planShore plan := by
  cases hp : (UnitCost.initialPlan G degrees).value with
  | none => simp [UnitCost.witness, hp] at h
  | some plan =>
      have he : (planShore plan, (UnitCost.counts G plan).value) = p := by
        simpa [UnitCost.witness, hp, step] using h
      exact ⟨plan, congrArg Prod.fst he.symm⟩

/-- The H2 constructor actually returns a singleton predicate. -/
theorem h2_witness_shore_plan (G : CompactInstance n) (degrees : Fin n → Nat)
    (p : CompactPair n) (h : (H2Cost.witness G degrees).value = some p) :
    ∃ v : Fin n, p.1 = singletonShore v := by
  cases hp : (H2Cost.scan G degrees (List.finRange n)).value with
  | none =>
      simp only [H2Cost.witness, hp] at h
      cases h
  | some v =>
      have he : (singletonShore v, (H2Cost.counts G v).value) = p := by
        simpa only [H2Cost.witness, hp, step, Option.some.injEq] using h
      exact ⟨v, congrArg Prod.fst he.symm⟩

/-- A single H2 scan/allocation, followed by direct integer value evaluation. -/
def h2Candidate (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) : Counted (Option (DensityCandidate G)) :=
  let run := H2Cost.witness G degrees
  match hr : run.value with
  | none => ⟨none, run.operations+1⟩
  | some p =>
      let hy := (H2Cost.witness_correct G degrees hd p.1 p.2 hr).2.1
      let result := candidate G (simpleQuery p.1) p.2 hy
      ⟨some result.value, run.operations+result.operations+2⟩

@[simp] theorem h2_candidate_value (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) :
    (h2Candidate G degrees hd).value = solvedH2Candidate G degrees hd := by
  unfold h2Candidate
  dsimp only
  split
  · rename_i hr
    have hnone : h2WitnessFromDegrees G degrees = none := by
      rw [← H2Cost.witness_value]; exact hr
    unfold solvedH2Candidate
    split
    · rfl
    · rename_i p hp
      rw [hnone] at hp
      contradiction
  · rename_i p hr
    have hsome : h2WitnessFromDegrees G degrees = some p := by
      rw [← H2Cost.witness_value]; exact hr
    unfold solvedH2Candidate
    split
    · rename_i hn
      rw [hsome] at hn
      contradiction
    · rename_i q hq
      have he : p = q := Option.some.inj (hsome.symm.trans hq)
      subst q
      exact congrArg some (candidate_value G (simpleQuery p.1) p.2
        (H2Cost.witness_correct G degrees hd p.1 p.2 hr).2.1)

theorem h2_candidate_operations (G : CompactInstance n) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) :
    (h2Candidate G degrees hd).operations ≤ 15*n+35*G.support.length+25 := by
  have hw := H2Cost.witness_operations G degrees
  unfold h2Candidate
  dsimp only
  split
  · dsimp only; omega
  · rename_i p hr
    have hf := candidate_operations G (simpleQuery p.1) p.2
      (H2Cost.witness_correct G degrees hd p.1 p.2 hr).2.1 1 (fun _ => Nat.le_refl 1)
    dsimp only
    simp only [Nat.mul_add, Nat.mul_one] at hf
    omega

/-- Exactly four branch calls and one H2 computation. The append walks at most
four branch-candidate cells; every actual comparison is charged by select. -/
def completions (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) : Counted (List (DensityCandidate G)) :=
  let branches := branchCandidates G ha solve hs densityBranches
  let h2 := h2Candidate G degrees hd
  ⟨branches.value ++ h2.value.toList,
   branches.operations+h2.operations+2*branches.value.length+3⟩

@[simp] theorem completions_value (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    (completions G ha degrees hd solve hs).value =
      completedCandidates G ha degrees hd (semanticBranches solve) hs := by
  simp [completions, completedCandidates, solvedBranchCandidates]

theorem completions_length (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    (completions G ha degrees hd solve hs).value.length ≤ 5 := by
  rw [completions_value]
  exact completed_candidates_length G ha degrees hd (semanticBranches solve) hs

theorem completions_operations (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) (B D : Nat)
    (hsolve : ∀ j, (solve j).operations ≤ B)
    (hquery : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (completions G ha degrees hd solve hs).operations ≤
      4*B+4*reconstructionBudget n G.support.length D+15*n+35*G.support.length+60 := by
  have hb := branch_candidates_operations G ha solve hs densityBranches B D hsolve hquery
  have hh := h2_candidate_operations G degrees hd
  have hl : (branchCandidates G ha solve hs densityBranches).value.length ≤ 4 := by
    rw [branch_candidates_value]
    exact List.length_filterMap_le _ densityBranches
  have hfour : densityBranches.length = 4 := rfl
  rw [hfour] at hb
  dsimp only [completions]
  simp only [Nat.mul_add] at hb
  omega

/-- Measured global solver: one unit witness, four branch optimizers and H2 only
in the nonempty case, and the actual integer cross-product maximum. -/
def global (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) : Counted (DensityResult G) :=
  let initial := UnitCost.witness G degrees
  match hi : initial.value with
  | none => ⟨.empty, initial.operations+1⟩
  | some p =>
      let hy := (UnitCost.witness_correct G ha degrees hd p.1 p.2 hi).1
      let base := candidate G (simpleQuery p.1) p.2 hy
      let cs := completions G ha degrees hd solve hs
      let chosen := select base.value cs.value
      ⟨chosen.value.result, initial.operations+base.operations+cs.operations+chosen.operations+3⟩

@[simp] theorem global_value (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    (global G ha degrees hd solve hs).value = globalDensitySolver G ha degrees hd (semanticBranches solve) hs := by
  unfold global
  dsimp only
  split
  · rename_i hi
    have hn : initialUnitWitnessFromDegrees G degrees = none := by
      rw [← UnitCost.witness_value]; exact hi
    unfold globalDensitySolver
    split
    · rfl
    · rename_i p hp
      rw [hn] at hp
      contradiction
  · rename_i p hi
    have hp : initialUnitWitnessFromDegrees G degrees = some p := by
      rw [← UnitCost.witness_value]; exact hi
    unfold globalDensitySolver
    split
    · rename_i hn
      rw [hp] at hn
      contradiction
    · rename_i q hq
      have he : p = q := Option.some.inj (hp.symm.trans hq)
      subst q
      simp only [select_value, completions_value, finishFromInitial]
      exact congrArg (fun base => (selectCandidates base
        (completedCandidates G ha degrees hd (semanticBranches solve) hs)).result)
        (candidate_value G (simpleQuery p.1) p.2
          (UnitCost.witness_correct G ha degrees hd p.1 p.2 hi).1)

theorem global_operations (G : CompactInstance n) (ha : Active G) (degrees : Fin n → Nat)
    (hd : ∀ v, degrees v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) (B D : Nat)
    (hsolve : ∀ j, (solve j).operations ≤ B)
    (hquery : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (global G ha degrees hd solve hs).operations ≤
      4*B+4*reconstructionBudget n G.support.length D+50*n+70*G.support.length+150 := by
  have hw := UnitCost.witness_operations_le G degrees
  unfold global
  dsimp only
  split
  · dsimp only; omega
  · rename_i p hi
    have hf := candidate_operations G (simpleQuery p.1) p.2
      (UnitCost.witness_correct G ha degrees hd p.1 p.2 hi).1 1 (fun _ => Nat.le_refl 1)
    have hc := completions_operations G ha degrees hd solve hs B D hsolve hquery
    have hl := completions_length G ha degrees hd solve hs
    dsimp only
    rw [select_operations]
    simp only [Nat.mul_add, Nat.mul_one] at hf
    omega

/-- The degree vector is built once, then both vertex scans share indexed reads. -/
def withDegrees (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) : Counted (DensityResult G) :=
  let table := DegreeCost.build G
  let degrees := degreeRead table.value
  let hd : ∀ v, degrees v = vertexDegree G.support v := by
    intro v
    simp [degrees, table, degree_vector_correct]
  let result := global G ha degrees hd solve hs
  ⟨result.value, table.operations+result.operations⟩

@[simp] theorem with_degrees_value (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    (withDegrees G ha solve hs).value =
      globalDensitySolver G ha (degreeRead (degreeVector G)) (degree_vector_correct G) (semanticBranches solve) hs := by
  simp only [withDegrees, DegreeCost.build_value, global_value]

theorem with_degrees_operations (G : CompactInstance n) (ha : Active G) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) (B D : Nat)
    (hsolve : ∀ j, (solve j).operations ≤ B)
    (hquery : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (withDegrees G ha solve hs).operations ≤
      4*B+4*reconstructionBudget n G.support.length D+60*n+90*G.support.length+160 := by
  have hg := global_operations G ha (degreeRead (DegreeCost.build G).value)
    (by simp [degree_vector_correct]) solve hs B D hsolve hquery
  have hd := DegreeCost.build_operations G
  unfold withDegrees
  dsimp only
  omega


/-- This equality is the final specialization hook: a measured implementation of
all four concrete branches refines the public concrete solver, including its
stored numerator, denominator, empty flag and compact witness. -/
theorem with_degrees_refines_executable (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve))
    (hrefines : semanticBranches solve = executableBranchSolver G ha) :
    (withDegrees G ha solve hs).value = executableDensitySolver G ha := by
  rw [with_degrees_value]
  simp only [hrefines, executableDensitySolver]

/-- Correctness of the counted global assembly is inherited by exact functional
refinement, independently of any numerical cost bounds. -/
theorem with_degrees_correct (G : CompactInstance n) (ha : Active G)
    (solve : MeasuredBranchSolver n) (hs : BranchSolverCorrect G (semanticBranches solve)) :
    DensityResultCorrect (withDegrees G ha solve hs).value := by
  rw [with_degrees_value]
  exact global_density_solver_correct G ha (degreeRead (degreeVector G)) (degree_vector_correct G)
    (semanticBranches solve) hs

end GlobalCost
end Paper2
