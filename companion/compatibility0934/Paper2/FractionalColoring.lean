import Paper2.ExpandedCopies

/-!
Genuine finite rational fractional f-edge colorings on distinguishable copies.
The definitions allow an empty support and zero capacities; this is useful for
clipping and isolate removal before rebuilding a positive compact instance.

An index statement is an attained optimum of the covering program. It is not
identified by definition with a maximum of degree and density expressions.
Real-weight versus rational-weight LP equivalence and matching-polytope
characterization are separate proof obligations.
-/

namespace Paper2

abbrev GraphCopy {n : Nat} (es : List (SupportEdge n)) :=
  UnitCopy (es.map SupportEdge.multiplicity)

abbrev GraphCopySelection {n : Nat} (es : List (SupportEdge n)) := GraphCopy es → Bool

def copyIncident {n : Nat} (es : List (SupportEdge n)) (v : Fin n)
    (c : GraphCopy es) : Bool :=
  decide ((unitCopyRecord es c).u = v ∨ (unitCopyRecord es c).v = v)

def copySetSize {n : Nat} (es : List (SupportEdge n)) (S : GraphCopySelection es) : Nat :=
  ((allUnitCopies (es.map SupportEdge.multiplicity)).filter S).length

def selectedCopyDegree {n : Nat} (es : List (SupportEdge n))
    (M : GraphCopySelection es) (v : Fin n) : Nat :=
  copySetSize es (fun c => M c && copyIncident es v c)

def IsFMatching {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (M : GraphCopySelection es) : Prop :=
  ∀ v, selectedCopyDegree es M v ≤ f v

/-- Repeated identical selections are permitted; their weights simply add. -/
abbrev FractionalColoringWeights {n : Nat} (es : List (SupportEdge n)) :=
  List (GraphCopySelection es × Rat)

def coloringTotal {n : Nat} {es : List (SupportEdge n)}
    (w : FractionalColoringWeights es) : Rat := (w.map Prod.snd).sum

def copyCoverage {n : Nat} (es : List (SupportEdge n))
    (w : FractionalColoringWeights es) (c : GraphCopy es) : Rat :=
  (w.map fun p => if p.1 c then p.2 else 0).sum

def IsFractionalColoring {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (w : FractionalColoringWeights es) : Prop :=
  (∀ p ∈ w, 0 ≤ p.2 ∧ IsFMatching es f p.1) ∧
    ∀ c, 1 ≤ copyCoverage es w c

/-- An attained minimum of the actual rational covering program. -/
def IsFractionalIndex {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat)
    (t : Rat) : Prop :=
  ∃ w : FractionalColoringWeights es, IsFractionalColoring es f w ∧
    coloringTotal w = t ∧
    ∀ w' : FractionalColoringWeights es, IsFractionalColoring es f w' → t ≤ coloringTotal w'

/-- Equality of edge families gives equality of the covering programs, rather
than merely an inequality between two proposed index formulas. -/
theorem fractional_coloring_family_congr {n : Nat} (es : List (SupportEdge n))
    (f g : Fin n → Nat) (h : ∀ M, IsFMatching es f M ↔ IsFMatching es g M)
    (w : FractionalColoringWeights es) :
    IsFractionalColoring es f w ↔ IsFractionalColoring es g w := by
  constructor
  · rintro ⟨hw,hcover⟩
    exact ⟨fun p hp => ⟨(hw p hp).1,(h p.1).mp (hw p hp).2⟩,hcover⟩
  · rintro ⟨hw,hcover⟩
    exact ⟨fun p hp => ⟨(hw p hp).1,(h p.1).mpr (hw p hp).2⟩,hcover⟩

theorem fractional_index_family_congr {n : Nat} (es : List (SupportEdge n))
    (f g : Fin n → Nat) (h : ∀ M, IsFMatching es f M ↔ IsFMatching es g M) (t : Rat) :
    IsFractionalIndex es f t ↔ IsFractionalIndex es g t := by
  constructor
  · rintro ⟨w,hw,ht,hmin⟩
    exact ⟨w,(fractional_coloring_family_congr es f g h w).mp hw,ht,
      fun w' hw' => hmin w' ((fractional_coloring_family_congr es f g h w').mpr hw')⟩
  · rintro ⟨w,hw,ht,hmin⟩
    exact ⟨w,(fractional_coloring_family_congr es f g h w).mpr hw,ht,
      fun w' hw' => hmin w' ((fractional_coloring_family_congr es f g h w').mp hw')⟩

theorem fractional_index_unique {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (a b : Rat) (ha : IsFractionalIndex es f a)
    (hb : IsFractionalIndex es f b) : a=b := by
  obtain ⟨wa,hwa,hta,hmina⟩ := ha
  obtain ⟨wb,hwb,htb,hminb⟩ := hb
  have hab := hmina wb hwb
  have hba := hminb wa hwa
  rw [hta] at hba
  rw [htb] at hab
  exact Rat.le_antisymm hab hba

/-- Count all incident copies in the actual global expanded universe. -/
theorem copy_incident_count {n : Nat} (es : List (SupportEdge n)) (v : Fin n) :
    copySetSize es (copyIncident es v) = vertexDegree es v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (((List.finRange e.multiplicity).map UnitCopy.here ++
      (allUnitCopies (es.map SupportEdge.multiplicity)).map UnitCopy.there).filter
        (copyIncident (e::es) v)).length = _
    rw [List.filter_append,List.length_append,List.filter_map,List.filter_map,
      List.length_map,List.length_map]
    change ((List.finRange e.multiplicity).filter
        (fun _ => decide (e.u=v ∨ e.v=v))).length +
      copySetSize es (copyIncident es v) = _
    rw [ih]
    have hf : (List.finRange e.multiplicity).filter (fun _ => true) = List.finRange e.multiplicity :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    by_cases he : e.u=v ∨ e.v=v <;>
      simp [he,vertexDegree,hf]

theorem selected_copy_degree_le {n : Nat} (es : List (SupportEdge n))
    (M : GraphCopySelection es) (v : Fin n) :
    selectedCopyDegree es M v ≤ vertexDegree es v := by
  have h := List.length_filter_le M
    ((allUnitCopies (es.map SupportEdge.multiplicity)).filter (copyIncident es v))
  rw [List.filter_filter] at h
  rw [← copy_incident_count es v]
  simpa [selectedCopyDegree,copySetSize,Bool.and_comm] using h


theorem coloring_total_nonnegative {n : Nat} (es : List (SupportEdge n))
    (w : FractionalColoringWeights es) (h : ∀ p ∈ w, 0 ≤ p.2) :
    0 ≤ coloringTotal w := by
  induction w with
  | nil => exact Rat.le_refl
  | cons p w ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [coloringTotal,List.map_cons,List.sum_cons] at ht ⊢
    grind

theorem fractional_coloring_total_nonnegative {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (w : FractionalColoringWeights es) (h : IsFractionalColoring es f w) :
    0 ≤ coloringTotal w :=
  coloring_total_nonnegative es w (fun p hp => (h.1 p hp).1)

theorem copy_coverage_le_total {n : Nat} (es : List (SupportEdge n))
    (w : FractionalColoringWeights es) (h : ∀ p ∈ w, 0 ≤ p.2) (c : GraphCopy es) :
    copyCoverage es w c ≤ coloringTotal w := by
  induction w with
  | nil => exact Rat.le_refl
  | cons p w ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [copyCoverage,coloringTotal,List.map_cons,List.sum_cons] at ht ⊢
    cases p.1 c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem fractional_coloring_total_ge_one {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (w : FractionalColoringWeights es) (h : IsFractionalColoring es f w)
    (c : GraphCopy es) : 1 ≤ coloringTotal w :=
  Rat.le_trans (h.2 c) (copy_coverage_le_total es w (fun p hp => (h.1 p hp).1) c)

/-- The edgeless covering program has the exact zero optimum for every capacity. -/
theorem empty_support_fractional_index {n : Nat} (f : Fin n → Nat) :
    IsFractionalIndex ([] : List (SupportEdge n)) f 0 := by
  refine ⟨[],?_,rfl,?_⟩
  · refine ⟨?_,?_⟩
    · intro p hp; cases hp
    · intro c; cases c
  · intro w hw
    exact fractional_coloring_total_nonnegative [] f w hw

end Paper2
