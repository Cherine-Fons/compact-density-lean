import Paper2Math.MatchingPolytopeClosure

/-!
Literal weights on the finite family of all actual f-matchings. This is the
standard fractional f-edge-coloring program: one nonnegative real weight per
matching, each edge copy covered to weight at least one. Aggregating repeated
list entries and enumerating this finite family preserve both every coverage
and the total, so the list representation introduces no restriction.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math
open Paper2

abbrev ActualMatching {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) :=
  {M : GraphCopySelection es // IsFMatching es f M}

instance actualMatchingFintype {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) :
    Fintype (ActualMatching es f) := Fintype.ofFinite _

abbrev CanonicalFractionalWeights {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) :=
  ActualMatching es f → ℝ

def canonicalColoringTotal {n : Nat} {es : List (SupportEdge n)} {f : Fin n → Nat}
    (w : CanonicalFractionalWeights es f) : ℝ := ∑ M, w M

def canonicalCopyCoverage {n : Nat} {es : List (SupportEdge n)} {f : Fin n → Nat}
    (w : CanonicalFractionalWeights es f) (c : GraphCopy es) : ℝ :=
  ∑ M, if M.val c then w M else 0

def IsCanonicalFractionalColoring {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : CanonicalFractionalWeights es f) : Prop :=
  (∀ M, 0 ≤ w M) ∧ ∀ c, 1 ≤ canonicalCopyCoverage w c

def IsCanonicalFractionalIndex {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (t : ℝ) : Prop :=
  ∃ w : CanonicalFractionalWeights es f, IsCanonicalFractionalColoring es f w ∧
    canonicalColoringTotal w = t ∧
    ∀ w' : CanonicalFractionalWeights es f,
      IsCanonicalFractionalColoring es f w' → t ≤ canonicalColoringTotal w'

def canonicalColoringToList {n : Nat} {es : List (SupportEdge n)} {f : Fin n → Nat}
    (w : CanonicalFractionalWeights es f) : RealFractionalColoringWeights es :=
  Finset.univ.toList.map fun M => (M.val, w M)

theorem canonical_to_list_total {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : CanonicalFractionalWeights es f) :
    realColoringTotal (canonicalColoringToList w) = canonicalColoringTotal w := by
  simp [realColoringTotal, canonicalColoringToList, canonicalColoringTotal, List.map_map,
    Function.comp_def]

theorem canonical_to_list_coverage {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : CanonicalFractionalWeights es f) (c : GraphCopy es) :
    realCopyCoverage es (canonicalColoringToList w) c = canonicalCopyCoverage w c := by
  simp [realCopyCoverage, canonicalColoringToList, canonicalCopyCoverage, List.map_map,
    Function.comp_def]

theorem canonical_to_list_coloring {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : CanonicalFractionalWeights es f) (hw : IsCanonicalFractionalColoring es f w) :
    IsRealFractionalColoring es f (canonicalColoringToList w) := by
  constructor
  · intro p hp
    obtain ⟨M, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hw.1 M, M.property⟩
  · intro c
    rw [canonical_to_list_coverage]
    exact hw.2 c

def realColoringToCanonical {n : Nat} {es : List (SupportEdge n)} (f : Fin n → Nat)
    (w : RealFractionalColoringWeights es) : CanonicalFractionalWeights es f :=
  fun M => (w.map fun p => if p.1 = M.val then p.2 else 0).sum

theorem actual_matching_delta_sum {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (M : GraphCopySelection es) (hM : IsFMatching es f M) (a : ℝ) :
    (∑ P : ActualMatching es f, if M = P.val then a else 0) = a := by
  classical
  have he (P : ActualMatching es f) : M = P.val ↔ P = (⟨M,hM⟩ : ActualMatching es f) := by
    constructor
    · intro h
      exact Subtype.ext h.symm
    · intro h
      subst P
      rfl
  simp_rw [he]
  simp

theorem real_to_canonical_total {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : RealFractionalColoringWeights es)
    (hw : ∀ p ∈ w, IsFMatching es f p.1) :
    canonicalColoringTotal (realColoringToCanonical f w) = realColoringTotal w := by
  classical
  induction w with
  | nil => simp [canonicalColoringTotal, realColoringToCanonical, realColoringTotal]
  | cons p w ih =>
    have hp := hw p (by simp)
    have htail := ih (fun q hq => hw q (by simp [hq]))
    change (∑ M : ActualMatching es f,
      ((if p.1 = M.val then p.2 else 0) + realColoringToCanonical f w M)) =
        p.2 + realColoringTotal w
    rw [Finset.sum_add_distrib, actual_matching_delta_sum es f p.1 hp]
    exact congrArg (fun t => p.2 + t) htail

theorem real_to_canonical_coverage {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : RealFractionalColoringWeights es)
    (hw : ∀ p ∈ w, IsFMatching es f p.1) (c : GraphCopy es) :
    canonicalCopyCoverage (realColoringToCanonical f w) c = realCopyCoverage es w c := by
  classical
  induction w with
  | nil => simp [canonicalCopyCoverage, realColoringToCanonical, realCopyCoverage]
  | cons p w ih =>
    have hp := hw p (by simp)
    have htail := ih (fun q hq => hw q (by simp [hq]))
    change (∑ M : ActualMatching es f,
      if M.val c then (if p.1 = M.val then p.2 else 0) + realColoringToCanonical f w M else 0) =
        (if p.1 c then p.2 else 0) + realCopyCoverage es w c
    have he (M : ActualMatching es f) :
        (if M.val c then (if p.1 = M.val then p.2 else 0) + realColoringToCanonical f w M else 0) =
        (if p.1 = M.val then (if p.1 c then p.2 else 0) else 0) +
          (if M.val c then realColoringToCanonical f w M else 0) := by
      by_cases hm : p.1 = M.val <;> cases hc : M.val c <;> simp [hm, hc]
    simp_rw [he]
    rw [Finset.sum_add_distrib, actual_matching_delta_sum es f p.1 hp]
    exact congrArg (fun t => (if p.1 c then p.2 else 0) + t) htail

theorem real_to_canonical_nonnegative {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : RealFractionalColoringWeights es) (hw : ∀ p ∈ w, 0 ≤ p.2)
    (M : ActualMatching es f) : 0 ≤ realColoringToCanonical f w M := by
  classical
  induction w with
  | nil => simp [realColoringToCanonical]
  | cons p w ih =>
    have hp := hw p (by simp)
    have htail := ih (fun q hq => hw q (by simp [hq]))
    change 0 ≤ (if p.1 = M.val then p.2 else 0) + realColoringToCanonical f w M
    apply add_nonneg ?_ htail
    split
    · exact hp
    · exact le_rfl

theorem real_to_canonical_coloring {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : RealFractionalColoringWeights es) (hw : IsRealFractionalColoring es f w) :
    IsCanonicalFractionalColoring es f (realColoringToCanonical f w) := by
  refine ⟨real_to_canonical_nonnegative es f w (fun p hp => (hw.1 p hp).1), ?_⟩
  intro c
  rw [real_to_canonical_coverage es f w (fun p hp => (hw.1 p hp).2)]
  exact hw.2 c

/-- Exact equivalence of the standard matching-weight program and the finite
list program, including attainment and the minimum, for every real value. -/
theorem canonical_fractional_index_iff_real {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (t : ℝ) :
    IsCanonicalFractionalIndex es f t ↔ IsRealFractionalIndex es f t := by
  constructor
  · rintro ⟨w, hw, ht, hmin⟩
    refine ⟨canonicalColoringToList w, canonical_to_list_coloring es f w hw, ?_, ?_⟩
    · rw [canonical_to_list_total, ht]
    · intro w' hw'
      have h := hmin (realColoringToCanonical f w') (real_to_canonical_coloring es f w' hw')
      rwa [real_to_canonical_total es f w' (fun p hp => (hw'.1 p hp).2)] at h
  · rintro ⟨w, hw, ht, hmin⟩
    refine ⟨realColoringToCanonical f w, real_to_canonical_coloring es f w hw, ?_, ?_⟩
    · rw [real_to_canonical_total es f w (fun p hp => (hw.1 p hp).2), ht]
    · intro w' hw'
      have h := hmin (canonicalColoringToList w') (canonical_to_list_coloring es f w' hw')
      rwa [canonical_to_list_total] at h

/-- The algorithm solves the literal real-weight program with one variable
for every actual f-matching of the original graph. -/
theorem executable_index_solver_is_canonical_fractional_index {n : Nat}
    (G : CompactInstance n) (ha : Active G) :
    IsCanonicalFractionalIndex G.support G.capacity
      (densityFractionValue (executableIndexSolver G ha).value : ℝ) :=
  (canonical_fractional_index_iff_real G.support G.capacity _).mpr
    (executable_index_solver_is_real_fractional_index G ha)

theorem general_index_ram_is_canonical_fractional_index {n : Nat} (G : CapacityInput n) :
    IsCanonicalFractionalIndex G.support G.capacity
      (densityFractionValue (capacityIndexFraction (GeneralIndexRAM.solve G).value) : ℝ) :=
  (canonical_fractional_index_iff_real G.support G.capacity _).mpr
    (general_index_ram_is_real_fractional_index G)

end Paper2Math
