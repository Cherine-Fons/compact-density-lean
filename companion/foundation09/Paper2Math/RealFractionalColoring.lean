import Paper2Math.RealCoverBridge
import Paper2.GeneralIndexCost

/-!
Real-weight interpretation of the same distinguishable-copy f-matching
covering program used in the verified Paper 2 implementation. The rational
minimizer is embedded without changing any selected matching. Conversely,
real covers are approximated from above to transfer every rational lower
bound. Matching-polytope sufficiency remains an explicit, separate premise
where it was already required by the rational index theorem.
-/

namespace Paper2

abbrev RealFractionalColoringWeights {n : Nat} (es : List (SupportEdge n)) :=
  List (GraphCopySelection es × ℝ)

def realColoringTotal {n : Nat} {es : List (SupportEdge n)}
    (w : RealFractionalColoringWeights es) : ℝ := (w.map Prod.snd).sum

def realCopyCoverage {n : Nat} (es : List (SupportEdge n))
    (w : RealFractionalColoringWeights es) (c : GraphCopy es) : ℝ :=
  (w.map fun p => if p.1 c then p.2 else 0).sum

def IsRealFractionalColoring {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : RealFractionalColoringWeights es) : Prop :=
  (∀ p ∈ w, 0 ≤ p.2 ∧ IsFMatching es f p.1) ∧
    ∀ c, 1 ≤ realCopyCoverage es w c

/-- An attained minimum of the real-weight covering program on the same
actual edge-copy selections. This is not defined as a density formula. -/
def IsRealFractionalIndex {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (t : ℝ) : Prop :=
  ∃ w : RealFractionalColoringWeights es, IsRealFractionalColoring es f w ∧
    realColoringTotal w = t ∧
    ∀ w' : RealFractionalColoringWeights es,
      IsRealFractionalColoring es f w' → t ≤ realColoringTotal w'

def rationalColoringToReal {n : Nat} {es : List (SupportEdge n)}
    (w : FractionalColoringWeights es) : RealFractionalColoringWeights es :=
  w.map fun p => (p.1, (p.2 : ℝ))

theorem rational_coloring_to_real_total {n : Nat} (es : List (SupportEdge n))
    (w : FractionalColoringWeights es) :
    realColoringTotal (rationalColoringToReal w) = (coloringTotal w : ℝ) :=
  Paper2Bridge.embed_rat_total w

theorem rational_coloring_to_real_coverage {n : Nat} (es : List (SupportEdge n))
    (w : FractionalColoringWeights es) (c : GraphCopy es) :
    realCopyCoverage es (rationalColoringToReal w) c = (copyCoverage es w c : ℝ) :=
  Paper2Bridge.embed_rat_coverage (fun (M : GraphCopySelection es) (c : GraphCopy es) => M c) w c

theorem rational_coloring_is_real_coloring {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (w : FractionalColoringWeights es)
    (hw : IsFractionalColoring es f w) :
    IsRealFractionalColoring es f (rationalColoringToReal w) :=
  Paper2Bridge.embed_rat_cover (IsFMatching es f) (fun M c => M c) w hw

/-- Every real cover has feasible rational covers with arbitrarily small increase
in total weight. No edge-copy expansion is performed by the implemented solver;
this is a proof of the two covering programs' mathematical relationship. -/
theorem real_coloring_rational_approximation {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (w : RealFractionalColoringWeights es)
    (hw : IsRealFractionalColoring es f w) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : FractionalColoringWeights es, IsFractionalColoring es f q ∧
      (coloringTotal q : ℝ) < realColoringTotal w + ε :=
  Paper2Bridge.exists_rational_cover_above (IsFMatching es f) (fun M c => M c) w hw ε hε

theorem real_coloring_lower_bound_iff_rational {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (t : ℝ) :
    (∀ w, IsRealFractionalColoring es f w → t ≤ realColoringTotal w) ↔
      (∀ q, IsFractionalColoring es f q → t ≤ (coloringTotal q : ℝ)) :=
  Paper2Bridge.real_lower_bound_iff_rat_lower_bound (IsFMatching es f) (fun M c => M c) t

theorem real_coloring_feasible_iff_rational {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) :
    (∃ w, IsRealFractionalColoring es f w) ↔
      (∃ q, IsFractionalColoring es f q) :=
  (Paper2Bridge.exists_rat_cover_iff_exists_real_cover (IsFMatching es f)
    (fun M c => M c)).symm

/-- The already verified rational optimum is also the manuscript's real-weight
optimum. This theorem carries no matching-polytope premise. -/
theorem rational_fractional_index_is_real {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (t : Rat) (ht : IsFractionalIndex es f t) :
    IsRealFractionalIndex es f (t : ℝ) :=
  Paper2Bridge.rational_index_is_real_index (IsFMatching es f) (fun M c => M c) t ht

theorem real_fractional_index_unique {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (a b : ℝ) (ha : IsRealFractionalIndex es f a)
    (hb : IsRealFractionalIndex es f b) : a = b := by
  obtain ⟨wa, hwa, hta, hmina⟩ := ha
  obtain ⟨wb, hwb, htb, hminb⟩ := hb
  have hab := hmina wb hwb
  have hba := hminb wa hwa
  rw [hta] at hba
  rw [htb] at hab
  exact le_antisymm hab hba

theorem real_coloring_degree_density_bound {n : Nat} (G : CompactInstance n)
    (w : RealFractionalColoringWeights G.support)
    (hw : IsRealFractionalColoring G.support G.capacity w) :
    ((max (degreeBound G) (globalDensity G) : Rat) : ℝ) ≤ realColoringTotal w :=
  Paper2Bridge.rational_lower_bound_real_cover (IsFMatching G.support G.capacity)
    (fun M c => M c) (max (degreeBound G) (globalDensity G))
    (fun q hq => fractional_coloring_degree_density_bound G q hq) w hw

theorem real_index_witness_lower_bound {n : Nat} (G : CompactInstance n)
    (witness : IndexWitness G) (w : RealFractionalColoringWeights G.support)
    (hw : IsRealFractionalColoring G.support G.capacity w) :
    (indexWitnessValue witness : ℝ) ≤ realColoringTotal w :=
  Paper2Bridge.rational_lower_bound_real_cover (IsFMatching G.support G.capacity)
    (fun M c => M c) (indexWitnessValue witness)
    (fun q hq => index_witness_lower_bound G witness q hq) w hw

theorem executable_index_solver_real_lower_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (w : RealFractionalColoringWeights G.support)
    (hw : IsRealFractionalColoring G.support G.capacity w) :
    (densityFractionValue (executableIndexSolver G ha).value : ℝ) ≤ realColoringTotal w :=
  Paper2Bridge.rational_lower_bound_real_cover (IsFMatching G.support G.capacity)
    (fun M c => M c) (densityFractionValue (executableIndexSolver G ha).value)
    (fun q hq => executable_index_solver_lower_bound G ha q hq) w hw

/-- This closes the real interpretation, while explicitly retaining the same
unresolved matching-polytope premise as the rational theorem. -/
theorem executable_index_solver_real_index_of_matching_polytope {n : Nat}
    (G : CompactInstance n) (ha : Active G) (hpoly : MatchingPolytopeSufficiency G) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (executableIndexSolver G ha).value : ℝ) :=
  rational_fractional_index_is_real G.support G.capacity _
    (executable_index_solver_of_matching_polytope G ha hpoly)

theorem general_index_real_index_of_matching_polytope {n : Nat} (G : CapacityInput n)
    (hpoly : ∀ P, prepareCapacityInput G = some P → MatchingPolytopeSufficiency P.graph) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (generalCapacityIndexSolver G)) : ℝ) :=
  rational_fractional_index_is_real G.support G.capacity _
    (general_index_of_matching_polytope G hpoly)

/-- Real-weight optimality attaches to the exact counted implementation,
including capacity clipping, empty support, and isolated vertices. -/
theorem general_index_ram_real_index_of_matching_polytope {n : Nat} (G : CapacityInput n)
    (hpoly : ∀ P, prepareCapacityInput G = some P → MatchingPolytopeSufficiency P.graph) :
    IsRealFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) : ℝ) :=
  rational_fractional_index_is_real G.support G.capacity _
    (GeneralIndexRAM.solve_index_of_matching_polytope G hpoly)

/-- The edgeless real covering program is unconditionally solved. -/
theorem empty_support_real_fractional_index {n : Nat} (f : Fin n → Nat) :
    IsRealFractionalIndex ([] : List (SupportEdge n)) f 0 := by
  have h := rational_fractional_index_is_real ([] : List (SupportEdge n)) f 0
    (empty_support_fractional_index f)
  simpa using h

end Paper2
