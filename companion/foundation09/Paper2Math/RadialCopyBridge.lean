import Paper2Math.RadialIntegralLift
import Paper2Math.ExactFractionalColoring

/-!
The radial projection theorem on the manuscript's literal support records and
distinguishable copy universe. Compact generators are bounded nonnegative
integer class counts satisfying the original vertex capacities.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math.Radial
open Paper2

local instance {n : Nat} : DecidableEq (SupportEdge n) := Classical.decEq _

abbrev SupportClass {n : Nat} (es : List (SupportEdge n)) := {e : SupportEdge n // e ∈ es}

instance supportClassDecidableEq {n : Nat} (es : List (SupportEdge n)) :
    DecidableEq (SupportClass es) := Classical.decEq _

instance supportClassFintype {n : Nat} (es : List (SupportEdge n)) : Fintype (SupportClass es) :=
  Fintype.ofList es.attach (by intro e; simp)

def copyClass {n : Nat} (es : List (SupportEdge n)) (c : GraphCopy es) : SupportClass es :=
  ⟨unitCopyRecord es c, unit_copy_record_mem es c⟩

theorem support_nodup {n : Nat} (G : CompactInstance n) : G.support.Nodup :=
  List.Nodup.of_map _ G.support_simple

theorem record_copy_count {n : Nat} (es : List (SupportEdge n)) (hn : es.Nodup)
    (e : SupportEdge n) :
    ((allUnitCopies (es.map SupportEdge.multiplicity)).filter
      (fun c => decide (unitCopyRecord es c = e))).length =
      if e ∈ es then e.multiplicity else 0 := by
  classical
  induction es with
  | nil => rfl
  | cons a es ih =>
    have htail := (List.nodup_cons.mp hn).2
    have hnot := (List.nodup_cons.mp hn).1
    change (((List.finRange a.multiplicity).map UnitCopy.here ++
      (allUnitCopies (es.map SupportEdge.multiplicity)).map UnitCopy.there).filter
        (fun c => decide (unitCopyRecord (a :: es) c = e))).length = _
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
      List.length_map, List.length_map]
    change ((List.finRange a.multiplicity).filter (fun _ => decide (a = e))).length +
      ((allUnitCopies (es.map SupportEdge.multiplicity)).filter
        (fun c => decide (unitCopyRecord es c = e))).length = _
    rw [ih htail]
    by_cases he : a = e
    · subst e
      simp [hnot]
    · simp [he, Ne.symm he]

theorem copy_class_fiber_card {n : Nat} (G : CompactInstance n) (c : SupportClass G.support) :
    (fiber (copyClass G.support) c).card = c.val.multiplicity := by
  classical
  have hf : fiber (copyClass G.support) c =
      Finset.univ.filter (fun a : GraphCopy G.support => unitCopyRecord G.support a = c.val) := by
    ext a
    simp [fiber, copyClass, Subtype.ext_iff]
  rw [hf]
  have hc := copy_set_card G.support (fun a => decide (unitCopyRecord G.support a = c.val))
  simp only [decide_eq_true_eq] at hc
  rw [hc]
  exact (record_copy_count G.support (support_nodup G) c.val).trans (ite_eq_left c.property)

def CompactCapacityCounts {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (z : SupportClass es → Nat) : Prop :=
  ∀ v, (∑ e, if e.val.u = v ∨ e.val.v = v then z e else 0) ≤ f v

theorem copy_degree_equals_class_sum {n : Nat} (es : List (SupportEdge n))
    (M : Finset (GraphCopy es)) (v : Fin n) :
    selectedCopyDegree es (selectionOfFinset M) v =
      ∑ e : SupportClass es, if e.val.u = v ∨ e.val.v = v then
        classCounts (copyClass es) M e else 0 := by
  classical
  rw [finset_selection_degree]
  rw [class_counts_predicate]
  rfl

theorem class_counts_capacity_iff {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (M : Finset (GraphCopy es)) :
    CompactCapacityCounts es f (classCounts (copyClass es) M) ↔
      IsFMatching es f (selectionOfFinset M) := by
  simp only [CompactCapacityCounts, IsFMatching, copy_degree_equals_class_sum]

def matchingVertices {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) :
    Set (GraphCopy es → ℝ) :=
  {x | ∃ M : GraphCopySelection es, IsFMatching es f M ∧ x = fun c => if M c then 1 else 0}

def compactIntegerVertices {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) :
    Set (SupportClass es → ℝ) :=
  {x | ∃ z : SupportClass es → Int,
    (∀ e, 0 ≤ z e ∧ z e ≤ (e.val.multiplicity : Int)) ∧
    (∀ v, (∑ e, if e.val.u = v ∨ e.val.v = v then z e else 0) ≤ (f v : Int)) ∧
    x = fun e => (z e : ℝ)}

theorem selection_generators_eq_matching {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) :
    selectionGenerators (copyClass es) (CompactCapacityCounts es f) = matchingVertices es f := by
  classical
  ext x
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨selectionOfFinset M, (class_counts_capacity_iff es f M).mp hM, ?_⟩
    ext c
    simp [incidenceVector, selectionOfFinset]
  · rintro ⟨M, hM, rfl⟩
    let N := Finset.univ.filter (fun c => M c = true)
    have hn : selectionOfFinset N = M := by funext c; simp [N, selectionOfFinset]
    refine ⟨N, (class_counts_capacity_iff es f N).mpr (hn ▸ hM), ?_⟩
    ext c
    simp [incidenceVector, N]

theorem count_generators_eq_integral {n : Nat} (G : CompactInstance n) :
    countGenerators (copyClass G.support) (CompactCapacityCounts G.support G.capacity) =
      compactIntegerVertices G.support G.capacity := by
  classical
  ext x
  constructor
  · rintro ⟨z, hz, hcap, rfl⟩
    refine ⟨(fun c => (z c : Int)), ?_, ?_, ?_⟩
    · intro c
      have hc := hz c
      rw [copy_class_fiber_card] at hc
      refine ⟨Int.natCast_nonneg _, ?_⟩
      change (z c : Int) ≤ (c.val.multiplicity : Int)
      exact_mod_cast hc
    · intro v
      dsimp only
      exact_mod_cast hcap v
    · ext c; simp
  · rintro ⟨z, hz, hcap, rfl⟩
    let y : SupportClass G.support → Nat := fun c => (z c).toNat
    have hy (c : SupportClass G.support) : (y c : Int) = z c := Int.toNat_of_nonneg (hz c).1
    refine ⟨y, ?_, ?_, ?_⟩
    · intro c
      rw [copy_class_fiber_card]
      have hc := (hz c).2
      rw [← hy c] at hc
      exact_mod_cast hc
    · intro v
      have hc := hcap v
      simp_rw [← hy] at hc
      exact_mod_cast hc
    · ext c
      exact_mod_cast (hy c).symm

/-- The first equivalence in the printed radial lemma, on the actual compact
integer polytope and the actual expanded f-matching incidence vectors. -/
theorem compact_expanded_radial_membership {n : Nat} (G : CompactInstance n) (t : ℝ) :
    (fun e : SupportClass G.support => (e.val.multiplicity : ℝ) / t) ∈
        convexHull ℝ (compactIntegerVertices G.support G.capacity) ↔
      (fun _ : GraphCopy G.support => t⁻¹) ∈ convexHull ℝ (matchingVertices G.support G.capacity) := by
  have h := radial_integral_projection_iff (copyClass G.support)
    (CompactCapacityCounts G.support G.capacity) t
  simpa only [copy_class_fiber_card, count_generators_eq_integral,
    selection_generators_eq_matching] using h

end Paper2Math.Radial
