import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith

/-!
Finite nonnegative fractional covering programs over rational and real weights.
The allowed objects and the objects they cover are unchanged. Every finite real
cover is approximated from above by rational weights, preserving feasibility.
Consequently, an attained rational minimum is also the attained real minimum.
No LP duality, matching integrality, or rational-polytope theorem is assumed.
-/

namespace Paper2Bridge

abbrev RatWeights (A : Type*) := List (A × ℚ)
abbrev RealWeights (A : Type*) := List (A × ℝ)

def ratTotal {A : Type*} (w : RatWeights A) : ℚ := (w.map Prod.snd).sum

def realTotal {A : Type*} (w : RealWeights A) : ℝ := (w.map Prod.snd).sum

def ratCoverage {A E : Type*} (covers : A → E → Bool)
    (w : RatWeights A) (e : E) : ℚ :=
  (w.map fun p => if covers p.1 e then p.2 else 0).sum

def realCoverage {A E : Type*} (covers : A → E → Bool)
    (w : RealWeights A) (e : E) : ℝ :=
  (w.map fun p => if covers p.1 e then p.2 else 0).sum

def IsRatCover {A E : Type*} (allowed : A → Prop) (covers : A → E → Bool)
    (w : RatWeights A) : Prop :=
  (∀ p ∈ w, 0 ≤ p.2 ∧ allowed p.1) ∧ ∀ e, 1 ≤ ratCoverage covers w e

def IsRealCover {A E : Type*} (allowed : A → Prop) (covers : A → E → Bool)
    (w : RealWeights A) : Prop :=
  (∀ p ∈ w, 0 ≤ p.2 ∧ allowed p.1) ∧ ∀ e, 1 ≤ realCoverage covers w e

def IsRatIndex {A E : Type*} (allowed : A → Prop) (covers : A → E → Bool)
    (t : ℚ) : Prop :=
  ∃ w, IsRatCover allowed covers w ∧ ratTotal w = t ∧
    ∀ w', IsRatCover allowed covers w' → t ≤ ratTotal w'

def IsRealIndex {A E : Type*} (allowed : A → Prop) (covers : A → E → Bool)
    (t : ℝ) : Prop :=
  ∃ w, IsRealCover allowed covers w ∧ realTotal w = t ∧
    ∀ w', IsRealCover allowed covers w' → t ≤ realTotal w'

def embedRatWeights {A : Type*} (w : RatWeights A) : RealWeights A :=
  w.map fun p => (p.1, (p.2 : ℝ))

theorem embed_rat_total {A : Type*} (w : RatWeights A) :
    realTotal (embedRatWeights w) = (ratTotal w : ℝ) := by
  induction w with
  | nil => simp [realTotal, ratTotal, embedRatWeights]
  | cons p w ih =>
    simp only [embedRatWeights, List.map_cons, realTotal, ratTotal,
      List.map_cons, List.sum_cons] at ih ⊢
    simp only [Rat.cast_add]
    exact congrArg (fun x => (p.2 : ℝ) + x) ih

theorem embed_rat_coverage {A E : Type*} (covers : A → E → Bool)
    (w : RatWeights A) (e : E) :
    realCoverage covers (embedRatWeights w) e = (ratCoverage covers w e : ℝ) := by
  induction w with
  | nil => simp [realCoverage, ratCoverage, embedRatWeights]
  | cons p w ih =>
    simp only [embedRatWeights, List.map_cons, realCoverage, ratCoverage,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [Rat.cast_add, ← ih]
    cases covers p.1 e <;> simp

theorem embed_rat_cover {A E : Type*} (allowed : A → Prop) (covers : A → E → Bool)
    (w : RatWeights A) (hw : IsRatCover allowed covers w) :
    IsRealCover allowed covers (embedRatWeights w) := by
  constructor
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    refine ⟨?_, (hw.1 q hq).2⟩
    change (0 : ℝ) ≤ (q.2 : ℝ)
    exact_mod_cast (hw.1 q hq).1
  · intro e
    rw [embed_rat_coverage]
    exact_mod_cast hw.2 e

/-- Each real list entry is paired with the same allowed object and a weakly
larger rational weight. This includes repeated objects without identification. -/
def DominatesRealWeights {A : Type*} (w : RealWeights A) (q : RatWeights A) : Prop :=
  List.Forall₂ (fun p r => p.1 = r.1 ∧ p.2 ≤ (r.2 : ℝ)) w q

theorem dominates_real_coverage {A E : Type*} (covers : A → E → Bool)
    {w : RealWeights A} {q : RatWeights A} (h : DominatesRealWeights w q) (e : E) :
    realCoverage covers w e ≤ (ratCoverage covers q e : ℝ) := by
  induction h with
  | nil => simp [realCoverage, ratCoverage]
  | @cons p r w q hpr htail ih =>
    rcases hpr with ⟨hsame, hweight⟩
    simp only [realCoverage, ratCoverage, List.map_cons, List.sum_cons, Rat.cast_add]
    cases he : covers p.1 e
    · have hre : covers r.1 e = false := by simpa [hsame] using he
      simpa [he, hre, realCoverage, ratCoverage] using ih
    · have hre : covers r.1 e = true := by simpa [hsame] using he
      simpa [he, hre, realCoverage, ratCoverage] using add_le_add hweight ih

theorem dominates_preserves_valid_weights {A : Type*} (allowed : A → Prop)
    {w : RealWeights A} {q : RatWeights A} (h : DominatesRealWeights w q)
    (hw : ∀ p ∈ w, 0 ≤ p.2 ∧ allowed p.1) :
    ∀ r ∈ q, 0 ≤ r.2 ∧ allowed r.1 := by
  induction h with
  | nil => simp
  | @cons p r w q hpr htail ih =>
    intro s hs
    rcases List.mem_cons.mp hs with hs | hs
    · subst s
      have hp := hw p (by simp)
      refine ⟨?_, ?_⟩
      · have hh : (0 : ℝ) ≤ (r.2 : ℝ) := le_trans hp.1 hpr.2
        exact_mod_cast hh
      · simpa [← hpr.1] using hp.2
    · exact ih (fun p hp => hw p (by simp [hp])) s hs

theorem dominates_preserves_cover {A E : Type*} (allowed : A → Prop)
    (covers : A → E → Bool) {w : RealWeights A} {q : RatWeights A}
    (h : DominatesRealWeights w q) (hw : IsRealCover allowed covers w) :
    IsRatCover allowed covers q := by
  refine ⟨dominates_preserves_valid_weights allowed h hw.1, ?_⟩
  intro e
  have hh : (1 : ℝ) ≤ (ratCoverage covers q e : ℝ) :=
    le_trans (hw.2 e) (dominates_real_coverage covers h e)
  exact_mod_cast hh

/-- Approximate any finite real weight list from above with arbitrarily small
increase in the total. The proof splits the tolerance recursively and handles
an empty list directly, so no nonempty-support assumption is hidden. -/
theorem exists_dominating_rational_weights {A : Type*} (w : RealWeights A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : RatWeights A, DominatesRealWeights w q ∧
      (ratTotal q : ℝ) < realTotal w + ε := by
  induction w generalizing ε with
  | nil =>
    refine ⟨[], List.Forall₂.nil, ?_⟩
    simpa [ratTotal, realTotal] using hε
  | cons p w ih =>
    have hhalf : (0 : ℝ) < ε / 2 := half_pos hε
    obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn (show p.2 < p.2 + ε / 2 by linarith)
    obtain ⟨q, hq, htotal⟩ := ih (ε / 2) hhalf
    refine ⟨(p.1, r) :: q, List.Forall₂.cons ⟨rfl, le_of_lt hrlo⟩ hq, ?_⟩
    simp only [ratTotal, realTotal, List.map_cons, List.sum_cons, Rat.cast_add]
    change (r : ℝ) + (ratTotal q : ℝ) < p.2 + realTotal w + ε
    linarith

theorem exists_rational_cover_above {A E : Type*} (allowed : A → Prop)
    (covers : A → E → Bool) (w : RealWeights A)
    (hw : IsRealCover allowed covers w) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : RatWeights A, IsRatCover allowed covers q ∧
      (ratTotal q : ℝ) < realTotal w + ε := by
  obtain ⟨q, hq, ht⟩ := exists_dominating_rational_weights w ε hε
  exact ⟨q, dominates_preserves_cover allowed covers hq hw, ht⟩

/-- Every rational lower bound valid for all rational covers is valid for all
real covers, without a linear-programming or integrality premise. -/
theorem rational_lower_bound_real_cover {A E : Type*} (allowed : A → Prop)
    (covers : A → E → Bool) (t : ℚ)
    (ht : ∀ q, IsRatCover allowed covers q → t ≤ ratTotal q)
    (w : RealWeights A) (hw : IsRealCover allowed covers w) :
    (t : ℝ) ≤ realTotal w := by
  by_contra hn
  have hgap : 0 < (t : ℝ) - realTotal w := sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨q, hq, hsmall⟩ := exists_rational_cover_above allowed covers w hw
    ((t : ℝ) - realTotal w) hgap
  have hbound : (t : ℝ) ≤ (ratTotal q : ℝ) := by exact_mod_cast ht q hq
  linarith

/-- An actual rational minimizing cover also attains the minimum among all
finite real-weight covers. This is the exact direction needed by Paper 2. -/
theorem rational_index_is_real_index {A E : Type*} (allowed : A → Prop)
    (covers : A → E → Bool) (t : ℚ) (ht : IsRatIndex allowed covers t) :
    IsRealIndex allowed covers (t : ℝ) := by
  obtain ⟨q, hq, htotal, hmin⟩ := ht
  refine ⟨embedRatWeights q, embed_rat_cover allowed covers q hq, ?_, ?_⟩
  · rw [embed_rat_total, htotal]
  · intro w hw
    exact rational_lower_bound_real_cover allowed covers t hmin w hw

/-- Real and rational covers have exactly the same real lower bounds.
This is an infimum statement as well as the finite-cover minimum bridge. -/
theorem real_lower_bound_iff_rat_lower_bound {A E : Type*} (allowed : A → Prop)
    (covers : A → E → Bool) (t : ℝ) :
    (∀ w, IsRealCover allowed covers w → t ≤ realTotal w) ↔
      (∀ q, IsRatCover allowed covers q → t ≤ (ratTotal q : ℝ)) := by
  constructor
  · intro ht q hq
    have hh := ht (embedRatWeights q) (embed_rat_cover allowed covers q hq)
    simpa only [embed_rat_total] using hh
  · intro ht w hw
    by_contra hn
    have hgap : 0 < t - realTotal w := sub_pos.mpr (lt_of_not_ge hn)
    obtain ⟨q, hq, hsmall⟩ := exists_rational_cover_above allowed covers w hw
      (t - realTotal w) hgap
    have hbound := ht q hq
    linarith

/-- Nonnegative covering feasibility itself does not depend on choosing
rational or real coefficients. -/
theorem exists_rat_cover_iff_exists_real_cover {A E : Type*} (allowed : A → Prop)
    (covers : A → E → Bool) :
    (∃ q, IsRatCover allowed covers q) ↔ (∃ w, IsRealCover allowed covers w) := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨embedRatWeights q, embed_rat_cover allowed covers q hq⟩
  · rintro ⟨w, hw⟩
    obtain ⟨q, hq, _⟩ := exists_rational_cover_above allowed covers w hw 1 zero_lt_one
    exact ⟨q, hq⟩

end Paper2Bridge
