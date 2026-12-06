import Paper2.MatchingInitializer
import Paper2.FirstEndpointMainCertificate

/-! Algorithm 3 with the ordered matching initializer and the measured first-eligible reconstruction.
The original global facade stays available for comparison under its historical witness convention. -/

namespace Paper2.MatchingSeed

open UnitCost OracleRAM GlobalCost
variable {n : Nat}

/-- Any admissible baseline of score at least one suffices for the ordered four-branch/H2 fold. -/
theorem select_unit_base_value (G : CompactInstance n) (ha : Active G) (d : Fin n → Nat)
    (hd : ∀ v, d v = vertexDegree G.support v) (solve : DensityBranch → Option (Shore n))
    (hs : BranchSolverCorrect G solve) (base : DensityCandidate G) (hl : 1 ≤ base.score) :
    (selectCandidates base (FirstEndpointGlobal.completedCandidates G ha d hd solve hs)).score = globalDensity G := by
  have hsig := FirstEndpointGlobal.select_signature_eq base base _ _ rfl
    (FirstEndpointGlobal.completed_candidates_signatures G ha d hd solve hs)
  have he := ((FirstEndpointGlobal.signature_eq_iff _ _).1 hsig).1
  change densityFractionValue _ = _
  rw [he]
  let best := selectCandidates base (completedCandidates G ha d hd solve hs)
  have hdom := select_candidates_dominates base (completedCandidates G ha d hd solve hs)
  change best.score = _
  apply Rat.le_antisymm
  · rw [DensityCandidate.score, best.represents]
    exact globalDensity_dominates G best.shore best.counts best.admissible
  · rcases global_density_branch_reduction G ha ⟨_,_,base.admissible⟩ with hu | hb | hh
    · rw [hu]; exact Rat.le_trans hl hdom.1
    · obtain ⟨j,hne,hj⟩ := hb
      obtain ⟨c,hm,hc⟩ := nonempty_branch_candidate G ha solve hs j hne
      rw [hj, ← hc]; exact hdom.2 c (List.mem_append.mpr (Or.inl hm))
    · obtain ⟨U,ys,hy,hcap,hb,_,_,hv⟩ := hh
      obtain ⟨c,hm,hc⟩ := nonempty_h2_candidate G d hd ⟨U,hy.1,hcap,hb⟩
      rw [hv, ← hc]; exact hdom.2 c (List.mem_append.mpr (Or.inr (by simp [hm])))

/-- Score the initialized compact pair and run the original measured candidate sequence and tie rule. -/
def global (G : CompactInstance n) (ha : Active G) (d : Fin n → Nat)
    (hd : ∀ v, d v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) : Counted (DensityResult G) :=
  let initial := run G d
  match hi : initial.value with
  | none => ⟨.empty, initial.operations+1⟩
  | some (U,ys) =>
    let valid := run_spec G ha d hd
    let hy : CompactAdmissible G (shoreValue U) ys := (by simpa only [initial, hi] using valid :
      CompactAdmissible G (shoreValue U) ys ∧ (1 : Rat) ≤ compactPairDensity G (shoreValue U) ys ∧ ∀ v, (U v).2 ≤ 3).1
    let base := candidate G U ys hy
    let cs := FirstEndpointRAM.completions G ha d hd solve hs
    let chosen := select base.value cs.value
    ⟨chosen.value.result, initial.operations+base.operations+cs.operations+chosen.operations+3⟩

theorem global_spec (G : CompactInstance n) (ha : Active G) (d : Fin n → Nat)
    (hd : ∀ v, d v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) :
    DensityResultCorrect (global G ha d hd solve hs).value ∧
      densityFractionValue (densityResultFraction (global G ha d hd solve hs).value) = globalDensity G ∧
      LiteralDensityResult (global G ha d hd solve hs).value := by
  unfold global
  dsimp only
  split
  · rename_i hn
    have hw := run_spec G ha d hd
    rw [hn] at hw
    exact ⟨fun U ys hy => hw ⟨U,ys,hy⟩, by rw [globalDensity_of_empty G hw]; exact zero_density_fraction_value, trivial⟩
  · rename_i U ys hi
    have hw := run_spec G ha d hd
    rw [hi] at hw
    let base := candidateFromAdmissible G (shoreValue U) ys hw.1
    have hl : 1 ≤ base.score := by rw [DensityCandidate.score, base.represents]; exact hw.2.1
    have hv := select_unit_base_value G ha d hd (semanticBranches solve) hs base hl
    have hb := select_candidates_literal base _ (candidate_from_admissible_literal _ _ _ _)
      (FirstEndpointGlobal.completed_candidates_literal G ha d hd (semanticBranches solve) hs)
    simp only [select_value, FirstEndpointRAM.completions_value, candidate_value]
    refine ⟨?_,hv,candidate_result_literal _ hb⟩
    intro V zs hz
    change compactPairDensity G V zs ≤ (selectCandidates base _).score
    rw [hv]
    exact globalDensity_dominates G V zs hz

theorem global_operations (G : CompactInstance n) (ha : Active G) (d : Fin n → Nat)
    (hd : ∀ v, d v = vertexDegree G.support v) (solve : MeasuredBranchSolver n)
    (hs : BranchSolverCorrect G (semanticBranches solve)) (B D : Nat)
    (hsolve : ∀ j, (solve j).operations ≤ B)
    (hquery : ∀ j U, (solve j).value = some U → ∀ v, (U v).2 ≤ D) :
    (global G ha d hd solve hs).operations ≤
      4*B+4*reconstructionBudget n G.support.length D+50*n+70*G.support.length+150 := by
  have hw := run_operations G d
  unfold global
  dsimp only
  split
  · dsimp only; omega
  · rename_i U ys hi
    have hv := run_spec G ha d hd
    rw [hi] at hv
    have hf := candidate_operations G U ys hv.1 3 hv.2.2
    have hc := FirstEndpointRAM.completions_operations G ha d hd solve hs B D hsolve hquery
    have hl := FirstEndpointRAM.completions_length G ha d hd solve hs
    dsimp only
    rw [select_operations]
    omega

/-- Build one reusable degree table, then run the stored-branch, first-endpoint implementation. -/
def countedDensitySolver (G : CompactInstance n) (ha : Active G) : Counted (DensityResult G) :=
  let table := DegreeCost.build G
  let d := degreeRead table.value
  let hd : ∀ v, d v = vertexDegree G.support v := by simp [d, table, degree_vector_correct]
  let models := DensityRAM.concreteResidualModel G
  let result := global G ha d hd (StoredDensityRAM.measuredBranches G ha models)
    (StoredDensityRAM.measured_branches_correct G ha models)
  ⟨result.value,table.operations+result.operations⟩

/-- The corrected input-dependent work fits the original composed budget, including the extra two
membership operations per matching-shore lookup. No number is charged by its bit length. -/
theorem counted_density_solver_operations (G : CompactInstance n) (ha : Active G) :
    (countedDensitySolver G ha).operations ≤ StoredDensityRAM.compositionBudget G
      (residualOracleBudget n G.support.length) (100*(n+4)) := by
  let models := DensityRAM.concreteResidualModel G
  let C := residualOracleBudget n G.support.length
  let D := 100*(n+4)
  let B := BranchRAM.solverBudget (strongBranchFuel G) C (scalarBudget n G.support.length D) +
    StoredShoreCost.materializationBudget n D + 1
  let d := degreeRead (DegreeCost.build G).value
  have hd : ∀ v, d v = vertexDegree G.support v := by simp [d, degree_vector_correct]
  have hsolve : ∀ j, (StoredDensityRAM.measuredBranches G ha models j).operations ≤ B := by
    apply StoredDensityRAM.stored_branches_operations
    · intro j; exact BranchRAM.solve_operations G ha j (models j)
    · intro j U hU v; exact BranchRAM.solve_lookup_bound G ha j (models j) U hU v
  have hquery := StoredDensityRAM.stored_branches_reads (DensityRAM.measuredBranches G ha models)
  have hg := global_operations G ha d hd (StoredDensityRAM.measuredBranches G ha models)
    (StoredDensityRAM.measured_branches_correct G ha models) B 1 hsolve hquery
  have ht := DegreeCost.build_operations G
  change (DegreeCost.build G).operations + (global G ha d hd (StoredDensityRAM.measuredBranches G ha models)
    (StoredDensityRAM.measured_branches_correct G ha models)).operations ≤ _
  change _ ≤ 4*B+4*reconstructionBudget n G.support.length 1 +60*n+90*G.support.length+160
  omega

/-- Attained global value, literal integers, output size, and arithmetic/comparison rate for the
fully specialized executable with the printed residual-matching initialization. -/
theorem counted_density_solver_certificate (G : CompactInstance n) (ha : Active G) :
    let r := countedDensitySolver G ha
    DensityResultCorrect r.value ∧ densityFractionValue (densityResultFraction r.value) = globalDensity G ∧
      magnitudeBitLength (densityResultFraction r.value).numerator ≤ multiplicityInputBits G.support+2 ∧
      magnitudeBitLength (densityResultFraction r.value).denominator ≤ multiplicityInputBits G.support+2 ∧
      densityResultPayloadBits r.value ≤ n+3*multiplicityInputBits G.support+4 ∧
      r.operations ≤ 864000000000*incidenceDimension G*(incidenceDimension G).log2*
        exactAtomicFamilyCarrier n G.support.length*(n+3)^3*(G.support.length+n)^2 := by
  let models := DensityRAM.concreteResidualModel G
  have hs := global_spec G ha (degreeRead (DegreeCost.build G).value)
    (by simp [degree_vector_correct]) (StoredDensityRAM.measuredBranches G ha models)
    (StoredDensityRAM.measured_branches_correct G ha models)
  have hl : LiteralDensityResult (countedDensitySolver G ha).value := hs.2.2
  have hb := literal_result_bit_bounds G ha _ hl
  refine ⟨hs.1, hs.2.1, hb.1, hb.2, literal_result_payload_bit_bound G ha _ hl, ?_⟩
  have hop := Nat.le_trans (counted_density_solver_operations G ha)
    (StoredDensityRAM.composition_budget_le_previous G _)
  have h := Nat.le_trans hop (StoredDensityRAM.previous_composition_shifted_rate G)
  have hd := DensityRAM.compact_support_dimension_lower_bounds G
  have hg := DensityRAM.shifted_graph_factors_le_manuscript n G.support.length hd.1 hd.2.1
  have hm := Nat.mul_le_mul_left
    (1000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
      exactAtomicFamilyCarrier n G.support.length) hg
  have hgraph : (countedDensitySolver G ha).operations ≤
      72000000000*(incidenceDimension G+1)*((9*incidenceDimension G).log2+1)*
        exactAtomicFamilyCarrier n G.support.length*(n+3)^3*(G.support.length+n)^2 := by grind
  have hlog := DensityRAM.support_logarithmic_factor_bound (incidenceDimension G) (by omega)
  have hscale := Nat.mul_le_mul_left (72000000000*exactAtomicFamilyCarrier n G.support.length*
    (n+3)^3*(G.support.length+n)^2) hlog
  grind

/-- Historical and matching-initialized facades return the same optimum on every active input. -/
theorem historical_value_agreement (G : CompactInstance n) (ha : Active G) :
    densityFractionValue (densityResultFraction (countedDensitySolver G ha).value) =
      densityFractionValue (densityResultFraction (FirstEndpointRAM.countedDensitySolver G ha).value) :=
  (counted_density_solver_certificate G ha).2.1.trans (FirstEndpointRAM.counted_density_solver_value G ha).symm

/-- On an all-unit matching every feasible compact pair has density at most one. Odd parity
forces at least one unselected crossing copy whenever the full cut would give an even total. -/
theorem unit_matching_density_le (G : CompactInstance n) (hf : ∀ v, G.capacity v = 1)
    (hd : ∀ v, vertexDegree G.support v = 1) (U : Shore n) (ys : List Int)
    (hy : CompactAdmissible G U ys) : compactPairDensity G U ys ≤ 1 := by
  have he : shoreCapacity G U = shoreDegreeSum G.support U := by
    have hfun : G.capacity = vertexDegree G.support := funext (fun w => (hf w).trans (hd w).symm)
    simp only [shoreCapacity, shoreDegreeSum, hfun]
  have hdeg := shore_degree_identity G.support U
  have hx := fixed_shore_selection_scalar_feasible hy.2
  unfold scalarFeasible at hx
  unfold compactPairDensity boundaryVectorDensity scalarDensity
  apply (positive_fractions_le_iff _ 1 _ 1 (scalar_denominator_pos hx.2.2.2) (by decide)).2
  simp only [Int.mul_one,Int.one_mul]
  omega

private theorem select_keeps_max (G : CompactInstance n) (base : DensityCandidate G)
    (cs : List (DensityCandidate G)) (h : ∀ c ∈ cs, c.score ≤ base.score) :
    selectCandidates base cs = base := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := (positive_fractions_le_iff _ _ _ _ c.value.denominator_pos base.value.denominator_pos).1
      (h c (by simp))
    have hchoose : chooseCandidate base c = base := by
      unfold chooseCandidate
      exact ite_eq_right (by omega)
    rw [selectCandidates,hchoose]
    exact ih (fun x hx => h x (by simp [hx]))

/-- The matching baseline survives every branch and H2 comparison, including all ties, so the
final measured density output retains both ordered endpoints and precisely `[0,1]`. -/
theorem counted_density_solver_matching_witness (G : CompactInstance n) (ha : Active G)
    (hf : ∀ v, G.capacity v = 1) (hu : ∀ v, vertexDegree G.support v = 1)
    (hq : 2 ≤ totalMultiplicity G.support) (a b : SupportEdge n) (es : List (SupportEdge n))
    (he : G.support = a :: b :: es) :
    densityResultWitness (countedDensitySolver G ha).value = some (shore a b,[0,1]) := by
  let d := degreeRead (DegreeCost.build G).value
  have hd : ∀ v, d v = vertexDegree G.support v := by simp [d, degree_vector_correct]
  have hr := run_matching G d hd hf hu hq a b es he
  have hw := first_two_witness G a b es he hf hu
  let models := DensityRAM.concreteResidualModel G
  let solve := StoredDensityRAM.measuredBranches G ha models
  let hs := StoredDensityRAM.measured_branches_correct G ha models
  change densityResultWitness (global G ha d hd solve hs).value = _
  unfold global
  dsimp only
  split
  · rename_i hn; rw [hr] at hn; contradiction
  · rename_i U ys hi
    rw [hr] at hi
    cases Option.some.inj hi
    simp only [select_value, candidate_value, pair_query_value, FirstEndpointRAM.completions_value]
    rw [select_keeps_max]
    · rfl
    · intro c _
      change densityFractionValue c.value ≤ densityFractionValue (fractionFromAdmissible G (shore a b) [0,1] hw.2.2.1)
      rw [c.represents, fraction_from_admissible_value, hw.2.2.2]
      exact unit_matching_density_le G hf hu c.shore c.counts c.admissible

end Paper2.MatchingSeed
