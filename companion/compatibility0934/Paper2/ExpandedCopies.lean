import Paper2.GlobalDensity

/-!
Distinct explicit copies and the compact count correspondence.

A copy is identified by a position in an ordered support-record list and a
local index in `Fin q`. A Boolean selection assigns a separate choice to each
such copy. Crossing records are filtered before forming the selection type,
so internal edges are never partially selected. Internal copies are enumerated
independently and counted in full. No efficient expansion algorithm is claimed.
-/

namespace Paper2

private theorem filter_true_list {α : Type} (xs : List α) :
    xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (fun _ _ => rfl)

/-- A distinct unit copy: `there` advances the support-record position and
`here i` identifies local copy `i` of that record. -/
inductive UnitCopy : List Nat → Type
  | here {q : Nat} {qs : List Nat} (copyIndex : Fin q) : UnitCopy (q :: qs)
  | there {q : Nat} {qs : List Nat} (copy : UnitCopy qs) : UnitCopy (q :: qs)

/-- Enumerate every distinguishable unit copy exactly by its two indices. -/
def allUnitCopies : (qs : List Nat) → List (UnitCopy qs)
  | [] => []
  | q :: qs => (List.finRange q).map UnitCopy.here ++
      (allUnitCopies qs).map UnitCopy.there

theorem mem_all_unit_copies {qs : List Nat} (copy : UnitCopy qs) :
    copy ∈ allUnitCopies qs := by
  induction copy with
  | here i => simp [allUnitCopies, List.mem_finRange]
  | there copy ih => simp [allUnitCopies, ih]

theorem all_unit_copies_nodup (qs : List Nat) : (allUnitCopies qs).Nodup := by
  induction qs with
  | nil => simp [allUnitCopies]
  | cons q qs ih =>
    apply List.nodup_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · exact (List.nodup_finRange q).map UnitCopy.here
        (by intro a b hab heq; cases heq; exact hab rfl)
    · exact ih.map UnitCopy.there
        (by intro a b hab heq; cases heq; exact hab rfl)
    · intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      cases hab

theorem all_unit_copies_length (qs : List Nat) :
    (allUnitCopies qs).length = qs.sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [allUnitCopies, ih]

/-- A genuine explicit subset, represented by its characteristic function. -/
abbrev ExplicitCopySelection (qs : List Nat) := UnitCopy qs → Bool

def selectedUnitCopies (qs : List Nat) (F : ExplicitCopySelection qs) :
    List (UnitCopy qs) := (allUnitCopies qs).filter F

theorem selected_unit_copies_nodup (qs : List Nat) (F : ExplicitCopySelection qs) :
    (selectedUnitCopies qs F).Nodup :=
  (all_unit_copies_nodup qs).filter F

def copyRowCount {q : Nat} (F : Fin q → Bool) : Nat :=
  ((List.finRange q).filter F).length

theorem copy_row_count_le {q : Nat} (F : Fin q → Bool) : copyRowCount F ≤ q := by
  have h := List.length_filter_le F (List.finRange q)
  simpa [copyRowCount] using h

/-- Counts are computed from the actual subset in each support record. -/
def explicitCopyCounts : (qs : List Nat) → ExplicitCopySelection qs → List Int
  | [], _ => []
  | _q :: qs, F => (copyRowCount (fun i => F (UnitCopy.here i)) : Int) ::
      explicitCopyCounts qs (fun c => F (UnitCopy.there c))

theorem explicit_copy_counts_bounded (qs : List Nat) (F : ExplicitCopySelection qs) :
    IntegerBoundaryBounds (explicitCopyCounts qs F) (qs.map (fun q : Nat => (q : Int))) := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    have hq := copy_row_count_le (fun i => F (UnitCopy.here i))
    exact .cons (by omega) (by dsimp; omega) (ih _)

/-- Summing the compact coordinates equals the cardinality of the explicit subset. -/
theorem explicit_copy_counts_sum (qs : List Nat) (F : ExplicitCopySelection qs) :
    (explicitCopyCounts qs F).sum = ((selectedUnitCopies qs F).length : Int) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [explicitCopyCounts, List.sum_cons, selectedUnitCopies, allUnitCopies,
      List.filter_append, List.filter_map, List.length_append, List.length_map]
    change (copyRowCount (fun i => F (UnitCopy.here i)) : Int) +
      (explicitCopyCounts qs (fun c => F (UnitCopy.there c))).sum = _
    rw [ih]
    simp [selectedUnitCopies, copyRowCount, Function.comp_def, Int.natCast_add]

/-- Select the first `k` distinct local copies. -/
def prefixCopySelection (q k : Nat) : Fin q → Bool := fun i => decide (i.val < k)

theorem prefix_copy_selection_count (q k : Nat) (hk : k ≤ q) :
    copyRowCount (prefixCopySelection q k) = k := by
  induction q generalizing k with
  | zero =>
    have hzero : k = 0 := by omega
    subst k
    rfl
  | succ q ih =>
    cases k with
    | zero => simp [copyRowCount, prefixCopySelection]
    | succ k =>
      have hsmall : k ≤ q := by omega
      have hi : ((List.finRange q).filter (fun i => decide (i.val < k))).length = k :=
        ih k hsmall
      simpa [copyRowCount, prefixCopySelection, List.finRange_succ,
        List.filter_map, Function.comp_def] using congrArg Nat.succ hi

/-- Every bounded integer coordinate vector is realized by an explicit subset.
Different subsets with the same counts need not be equal. -/
theorem explicit_copy_counts_surjective (qs : List Nat) (ys : List Int)
    (h : IntegerBoundaryBounds ys (qs.map (fun q : Nat => (q : Int)))) :
    ∃ F : ExplicitCopySelection qs, explicitCopyCounts qs F = ys := by
  induction qs generalizing ys with
  | nil =>
    cases h
    refine ⟨?_, ?_⟩
    · intro c; cases c
    · rfl
  | cons q qs ih =>
    cases h with
    | cons hy0 hyq ht =>
      rename_i y ys
      change y ≤ (q : Int) at hyq
      obtain ⟨Ft, hFt⟩ := ih ys ht
      let F : ExplicitCopySelection (q :: qs) := fun c =>
        match c with
        | .here i => prefixCopySelection q y.toNat i
        | .there j => Ft j
      refine ⟨F, ?_⟩
      have hyNat : y.toNat ≤ q := by omega
      have hyBack : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
      simp [F, explicitCopyCounts, prefix_copy_selection_count q y.toNat hyNat,
        hFt, hyBack]

/-- The support record underlying an explicitly indexed copy. -/
def unitCopyRecord {n : Nat} : (es : List (SupportEdge n)) →
    UnitCopy (es.map SupportEdge.multiplicity) → SupportEdge n
  | [], c => nomatch c
  | e :: _, .here _ => e
  | _ :: es, .there c => unitCopyRecord es c

theorem unit_copy_record_mem {n : Nat} (es : List (SupportEdge n))
    (c : UnitCopy (es.map SupportEdge.multiplicity)) : unitCopyRecord es c ∈ es := by
  induction es with
  | nil => cases c
  | cons e es ih =>
    cases c with
    | here i => exact List.mem_cons_self
    | there j => exact List.mem_cons_of_mem e (ih j)

private theorem unit_copy_record_cast {n : Nat} (es fs : List (SupportEdge n))
    (h : es = fs) (c : UnitCopy (es.map SupportEdge.multiplicity)) :
    unitCopyRecord fs (cast (congrArg (fun xs => UnitCopy (xs.map SupportEdge.multiplicity)) h) c) =
      unitCopyRecord es c := by
  cases h
  rfl

private def consCopyLift {q : Nat} {qs rs : List Nat} (lift : UnitCopy qs → UnitCopy rs) :
    UnitCopy (q :: qs) → UnitCopy (q :: rs)
  | .here i => .here i
  | .there c => .there (lift c)

private theorem cast_inj_copy {α β : Type} (h : α = β) (a b : α)
    (hab : cast h a = cast h b) : a = b := by
  cases h
  exact hab

private theorem cons_copy_lift_injective {q : Nat} {qs rs : List Nat}
    (lift : UnitCopy qs → UnitCopy rs)
    (hi : ∀ a b, lift a = lift b → a = b)
    (a b : UnitCopy (q :: qs)) (hab : consCopyLift lift a = consCopyLift lift b) : a = b := by
  cases a with
  | here i =>
    cases b with
    | here j => cases hab; rfl
    | there c => cases hab
  | there c =>
    cases b with
    | here j => cases hab
    | there d => exact congrArg UnitCopy.there (hi c d (UnitCopy.there.inj hab))

/-- Include the copies of filtered support records into the one global copy universe. -/
def liftFilteredUnitCopy {n : Nat} (p : SupportEdge n → Bool) :
    (es : List (SupportEdge n)) →
      UnitCopy ((es.filter p).map SupportEdge.multiplicity) →
      UnitCopy (es.map SupportEdge.multiplicity)
  | [], c => nomatch c
  | e :: es, c =>
    if hp : p e = true then
      consCopyLift (liftFilteredUnitCopy p es) (cast (by simp [hp]) c)
    else
      .there (liftFilteredUnitCopy p es (cast (by simp [hp]) c))

theorem lift_filtered_unit_copy_record {n : Nat} (p : SupportEdge n → Bool)
    (es : List (SupportEdge n))
    (c : UnitCopy ((es.filter p).map SupportEdge.multiplicity)) :
    unitCopyRecord es (liftFilteredUnitCopy p es c) = unitCopyRecord (es.filter p) c := by
  induction es with
  | nil => cases c
  | cons e es ih =>
    by_cases hp : p e = true
    · have he : (e :: es).filter p = e :: es.filter p := by simp [hp]
      let c' : UnitCopy (e.multiplicity :: (es.filter p).map SupportEdge.multiplicity) :=
        cast (congrArg (fun xs => UnitCopy (xs.map SupportEdge.multiplicity)) he) c
      have hrec := unit_copy_record_cast _ _ he c
      change unitCopyRecord (e :: es.filter p) c' = _ at hrec
      rw [← hrec]
      change unitCopyRecord (e :: es) (liftFilteredUnitCopy p (e :: es) c) = _
      simp only [liftFilteredUnitCopy, dite_eq_left hp]
      change unitCopyRecord (e :: es) (consCopyLift (liftFilteredUnitCopy p es) c') = _
      cases c' with
      | here i => rfl
      | there j => exact ih j
    · have he : (e :: es).filter p = es.filter p := by simp [hp]
      let c' : UnitCopy ((es.filter p).map SupportEdge.multiplicity) :=
        cast (congrArg (fun xs => UnitCopy (xs.map SupportEdge.multiplicity)) he) c
      have hrec := unit_copy_record_cast _ _ he c
      change unitCopyRecord (es.filter p) c' = _ at hrec
      rw [← hrec]
      simp only [liftFilteredUnitCopy, dite_eq_right hp]
      exact ih c'

/-- Filtering records never identifies two distinct unit copies. -/
theorem lift_filtered_unit_copy_injective {n : Nat} (p : SupportEdge n → Bool)
    (es : List (SupportEdge n)) :
    ∀ a b : UnitCopy ((es.filter p).map SupportEdge.multiplicity),
      liftFilteredUnitCopy p es a = liftFilteredUnitCopy p es b → a = b := by
  induction es with
  | nil => intro a; cases a
  | cons e es ih =>
    intro a b hab
    by_cases hp : p e = true
    · simp only [liftFilteredUnitCopy, dite_eq_left hp] at hab
      exact cast_inj_copy _ a b
        (cons_copy_lift_injective (liftFilteredUnitCopy p es) ih _ _ hab)
    · simp only [liftFilteredUnitCopy, dite_eq_right hp] at hab
      exact cast_inj_copy _ a b (ih _ _ (UnitCopy.there.inj hab))

/-- A global copy whose record satisfies the filter has a filtered copy index. -/
def restrictFilteredUnitCopy {n : Nat} (p : SupportEdge n → Bool) :
    (es : List (SupportEdge n)) → (c : UnitCopy (es.map SupportEdge.multiplicity)) →
      p (unitCopyRecord es c) = true → UnitCopy ((es.filter p).map SupportEdge.multiplicity)
  | [], c, _ => nomatch c
  | e :: es, .here i, hc => by
    have hp : p e = true := hc
    exact cast (by simp [hp]) (UnitCopy.here (qs := (es.filter p).map SupportEdge.multiplicity) i)
  | e :: es, .there c, hc =>
    if hp : p e = true then
      cast (by simp [hp])
        (UnitCopy.there (q := e.multiplicity) (restrictFilteredUnitCopy p es c hc))
    else
      cast (by simp [hp]) (restrictFilteredUnitCopy p es c hc)

theorem lift_restrict_filtered_unit_copy {n : Nat} (p : SupportEdge n → Bool)
    (es : List (SupportEdge n)) (c : UnitCopy (es.map SupportEdge.multiplicity))
    (hc : p (unitCopyRecord es c) = true) :
    liftFilteredUnitCopy p es (restrictFilteredUnitCopy p es c hc) = c := by
  induction es with
  | nil => cases c
  | cons e es ih =>
    cases c with
    | here i =>
      have hp : p e = true := hc
      simp [restrictFilteredUnitCopy, liftFilteredUnitCopy, hp, consCopyLift]
    | there c =>
      by_cases hp : p e = true <;>
        simp [restrictFilteredUnitCopy, liftFilteredUnitCopy, hp, consCopyLift, ih c hc]

/-- The embedding's image is exactly the global copies on filtered records. -/
theorem lift_filtered_unit_copy_image_iff {n : Nat} (p : SupportEdge n → Bool)
    (es : List (SupportEdge n)) (c : UnitCopy (es.map SupportEdge.multiplicity)) :
    (∃ a : UnitCopy ((es.filter p).map SupportEdge.multiplicity),
      liftFilteredUnitCopy p es a = c) ↔ p (unitCopyRecord es c) = true := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [lift_filtered_unit_copy_record]
    exact (List.mem_filter.mp (unit_copy_record_mem (es.filter p) a)).2
  · intro hc
    exact ⟨restrictFilteredUnitCopy p es c hc, lift_restrict_filtered_unit_copy p es c hc⟩

theorem restrict_lift_filtered_unit_copy {n : Nat} (p : SupportEdge n → Bool)
    (es : List (SupportEdge n))
    (a : UnitCopy ((es.filter p).map SupportEdge.multiplicity))
    (ha : p (unitCopyRecord es (liftFilteredUnitCopy p es a)) = true) :
    restrictFilteredUnitCopy p es (liftFilteredUnitCopy p es a) ha = a := by
  apply lift_filtered_unit_copy_injective p es
  exact lift_restrict_filtered_unit_copy p es (liftFilteredUnitCopy p es a) ha

abbrev ExpandedBoundarySelection {n : Nat} (es : List (SupportEdge n)) (U : Shore n) :=
  ExplicitCopySelection (boundaryCapacities es U)

/-- The same selection as a Boolean subset of the one global expanded graph. -/
def globalBoundarySelection {n : Nat} (es : List (SupportEdge n)) (U : Shore n)
    (F : ExpandedBoundarySelection es U) : ExplicitCopySelection (es.map SupportEdge.multiplicity) :=
  fun c => if hc : edgeCrosses U (unitCopyRecord es c) = true then
    F (restrictFilteredUnitCopy (edgeCrosses U) es c hc) else false

theorem global_boundary_selection_crosses {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U)
    (c : UnitCopy (es.map SupportEdge.multiplicity))
    (hc : globalBoundarySelection es U F c = true) :
    edgeCrosses U (unitCopyRecord es c) = true := by
  unfold globalBoundarySelection at hc
  split at hc
  · assumption
  · contradiction

/-- Passing from a boundary subset to the global graph and back preserves every choice. -/
theorem global_boundary_selection_on_lift {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U)
    (a : UnitCopy (boundaryCapacities es U)) :
    globalBoundarySelection es U F (liftFilteredUnitCopy (edgeCrosses U) es a) = F a := by
  have ha := (lift_filtered_unit_copy_image_iff (edgeCrosses U) es
    (liftFilteredUnitCopy (edgeCrosses U) es a)).mp ⟨a, rfl⟩
  simp only [globalBoundarySelection, dite_eq_left ha]
  exact congrArg F (restrict_lift_filtered_unit_copy (edgeCrosses U) es a ha)

/-- Every global subset contained in the boundary is represented by a boundary selection. -/
theorem global_boundary_selection_roundtrip {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (B : ExplicitCopySelection (es.map SupportEdge.multiplicity))
    (hB : ∀ c, B c = true → edgeCrosses U (unitCopyRecord es c) = true) :
    globalBoundarySelection es U (fun a => B (liftFilteredUnitCopy (edgeCrosses U) es a)) = B := by
  funext c
  by_cases hc : edgeCrosses U (unitCopyRecord es c) = true
  · simp [globalBoundarySelection, hc, lift_restrict_filtered_unit_copy]
  · have hb : B c = false := by
      cases he : B c with
      | false => rfl
      | true => exact False.elim (hc (hB c he))
    simp [globalBoundarySelection, hc, hb]

/-- Enumerate the selected subset with identities from the global expanded graph. -/
def selectedGlobalBoundaryCopies {n : Nat} (es : List (SupportEdge n)) (U : Shore n)
    (F : ExpandedBoundarySelection es U) : List (UnitCopy (es.map SupportEdge.multiplicity)) :=
  (selectedUnitCopies (boundaryCapacities es U) F).map (liftFilteredUnitCopy (edgeCrosses U) es)

theorem selected_global_boundary_copies_nodup {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U) :
    (selectedGlobalBoundaryCopies es U F).Nodup := by
  exact (selected_unit_copies_nodup _ F).map (liftFilteredUnitCopy (edgeCrosses U) es)
    (fun a b hab heq => hab (lift_filtered_unit_copy_injective _ _ a b heq))

theorem selected_global_boundary_copies_length {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U) :
    (selectedGlobalBoundaryCopies es U F).length =
      (selectedUnitCopies (boundaryCapacities es U) F).length := by
  exact List.length_map _

theorem mem_selected_global_boundary_copies_iff {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U)
    (c : UnitCopy (es.map SupportEdge.multiplicity)) :
    c ∈ selectedGlobalBoundaryCopies es U F ↔ globalBoundarySelection es U F c = true := by
  constructor
  · intro hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    rw [global_boundary_selection_on_lift es U F a]
    exact (List.mem_filter.mp ha).2
  · intro hc
    have hcross := global_boundary_selection_crosses es U F c hc
    let a := restrictFilteredUnitCopy (edgeCrosses U) es c hcross
    have ha : F a = true := by
      simpa only [globalBoundarySelection, dite_eq_left hcross] using hc
    exact List.mem_map.mpr ⟨a,
      List.mem_filter.mpr ⟨mem_all_unit_copies a, ha⟩,
      lift_restrict_filtered_unit_copy (edgeCrosses U) es c hcross⟩

/-- The mapped boundary subset is exactly the subset selected in the global graph,
up to enumeration order. Both lists have no duplicate copies. -/
theorem selected_global_boundary_copies_perm {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U) :
    (selectedGlobalBoundaryCopies es U F).Perm
      (selectedUnitCopies (es.map SupportEdge.multiplicity) (globalBoundarySelection es U F)) := by
  classical
  apply (List.perm_ext_iff_of_nodup (selected_global_boundary_copies_nodup es U F)
    (selected_unit_copies_nodup _ _)).mpr
  intro c
  rw [mem_selected_global_boundary_copies_iff]
  simp [selectedUnitCopies, mem_all_unit_copies]

def expandedBoundaryCount {n : Nat} (es : List (SupportEdge n)) (U : Shore n)
    (F : ExpandedBoundarySelection es U) : Nat :=
  (selectedUnitCopies (boundaryCapacities es U) F).length

/-- The boundary total really is the cardinality of a subset of the single global G_q. -/
theorem expanded_boundary_count_global_cardinality {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U) :
    expandedBoundaryCount es U F =
      (selectedUnitCopies (es.map SupportEdge.multiplicity) (globalBoundarySelection es U F)).length := by
  rw [expandedBoundaryCount, ← selected_global_boundary_copies_length es U F]
  exact (selected_global_boundary_copies_perm es U F).length_eq

def expandedCompactCounts {n : Nat} (es : List (SupportEdge n)) (U : Shore n)
    (F : ExpandedBoundarySelection es U) : List Int :=
  explicitCopyCounts (boundaryCapacities es U) F

theorem expanded_boundary_copy_crosses {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (c : UnitCopy (boundaryCapacities es U)) :
    edgeCrosses U (unitCopyRecord (boundaryEdges es U) c) = true := by
  have h := unit_copy_record_mem (boundaryEdges es U) c
  exact (List.mem_filter.mp h).2

/-- Every internal copy is counted, without a selection variable. -/
def expandedInternalCopies {n : Nat} (es : List (SupportEdge n)) (U : Shore n) :=
  (allUnitCopies (es.map SupportEdge.multiplicity)).filter
    (fun c => edgeIsInternal U (unitCopyRecord es c))

theorem expanded_internal_count_eq {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) : (expandedInternalCopies es U).length = internalMultiplicity es U := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (((List.finRange e.multiplicity).map UnitCopy.here ++
      (allUnitCopies (es.map SupportEdge.multiplicity)).map UnitCopy.there).filter
        (fun c => edgeIsInternal U (unitCopyRecord (e :: es) c))).length = _
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
      List.length_map, List.length_map]
    change ((List.finRange e.multiplicity).filter (fun _ => edgeIsInternal U e)).length +
      (expandedInternalCopies es U).length = _
    rw [ih]
    cases he : edgeIsInternal U e <;>
      simp [he, internalMultiplicity, edgeInternalCount, filter_true_list]

theorem expanded_compact_counts_bounded {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U) :
    GraphIntegerBoundaryCounts es U (expandedCompactCounts es U F) :=
  explicit_copy_counts_bounded _ _

theorem expanded_compact_counts_sum {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U) :
    (expandedCompactCounts es U F).sum = (expandedBoundaryCount es U F : Int) :=
  explicit_copy_counts_sum _ _

theorem compact_counts_have_explicit_selection {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (ys : List Int) (h : GraphIntegerBoundaryCounts es U ys) :
    ∃ F : ExpandedBoundarySelection es U, expandedCompactCounts es U F = ys :=
  explicit_copy_counts_surjective _ _ h

/-- Admissibility uses the independently counted cardinality of an explicit subset. -/
def ExpandedAdmissible {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U) : Prop :=
  shoreNonempty U ∧
    ((shoreCapacity G U : Int) + (expandedBoundaryCount G.support U F : Int)) % 2 = 1 ∧
    3 ≤ (shoreCapacity G U : Int) + (expandedBoundaryCount G.support U F : Int)

def expandedPairDensity {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U) : Rat :=
  scalarDensity (shoreCapacity G U : Int) ((expandedInternalCopies G.support U).length : Int)
    (expandedBoundaryCount G.support U F : Int)

theorem expanded_admissible_iff_compact {n : Nat} (G : CompactInstance n)
    (U : Shore n) (F : ExpandedBoundarySelection G.support U) :
    ExpandedAdmissible G U F ↔ CompactAdmissible G U (expandedCompactCounts G.support U F) := by
  have hb := expanded_compact_counts_bounded G.support U F
  simp only [ExpandedAdmissible, CompactAdmissible, FixedShoreSelection,
    expanded_compact_counts_sum]
  exact ⟨fun h => ⟨h.1, hb, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem expanded_pair_density_eq {n : Nat} (G : CompactInstance n)
    (U : Shore n) (F : ExpandedBoundarySelection G.support U) :
    expandedPairDensity G U F = compactPairDensity G U (expandedCompactCounts G.support U F) := by
  simp [expandedPairDensity, compactPairDensity, boundaryVectorDensity,
    expanded_internal_count_eq, expanded_compact_counts_sum]

/-- Lift each admissible compact pair to an explicit pair of exactly the same value. -/
theorem compact_admissible_has_expanded {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    ∃ F : ExpandedBoundarySelection G.support U, ExpandedAdmissible G U F ∧
      expandedCompactCounts G.support U F = ys ∧
      expandedPairDensity G U F = compactPairDensity G U ys := by
  obtain ⟨F, hF⟩ := compact_counts_have_explicit_selection G.support U ys hy.2.1
  refine ⟨F, (expanded_admissible_iff_compact G U F).mpr ?_, hF, ?_⟩
  · simpa [hF] using hy
  · rw [expanded_pair_density_eq, hF]

theorem expanded_family_nonempty_iff {n : Nat} (G : CompactInstance n) :
    (∃ U, ∃ F : ExpandedBoundarySelection G.support U, ExpandedAdmissible G U F) ↔
      ∃ U ys, CompactAdmissible G U ys := by
  constructor
  · rintro ⟨U, F, hF⟩
    exact ⟨U, expandedCompactCounts G.support U F, (expanded_admissible_iff_compact G U F).mp hF⟩
  · rintro ⟨U, ys, hy⟩
    obtain ⟨F, hF, _, _⟩ := compact_admissible_has_expanded G U ys hy
    exact ⟨U, F, hF⟩

/-- The complete sets of achievable rational values agree, not merely their bounds. -/
theorem expanded_compact_values_iff {n : Nat} (G : CompactInstance n) (r : Rat) :
    (∃ U, ∃ F : ExpandedBoundarySelection G.support U,
      ExpandedAdmissible G U F ∧ expandedPairDensity G U F = r) ↔
    ∃ U ys, CompactAdmissible G U ys ∧ compactPairDensity G U ys = r := by
  constructor
  · rintro ⟨U, F, ha, hr⟩
    refine ⟨U, expandedCompactCounts G.support U F,
      (expanded_admissible_iff_compact G U F).mp ha, ?_⟩
    exact (expanded_pair_density_eq G U F).symm.trans hr
  · rintro ⟨U, ys, ha, hr⟩
    obtain ⟨F, hF, _, hval⟩ := compact_admissible_has_expanded G U ys ha
    exact ⟨U, F, hF, hval.trans hr⟩

end Paper2
