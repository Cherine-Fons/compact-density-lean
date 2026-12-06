import Paper2.FlowDistances
import Paper2.FlowPathAugmentation

/-!
Critical-arc arithmetic tied to actual per-record pushes, and distance growth
between an orientation and a later tight reverse orientation. These lemmas are
ingredients of the counted Edmonds--Karp execution theorem, not that theorem.
-/

namespace Paper2
namespace Flow

def entryResidualCapacity (e : Entry V) (backward : Bool) : Nat :=
  if backward then e.amount else e.arc.capacity - e.amount

@[simp] theorem move_residual_capacity_eq_entry {entries : List (Entry V)} (m : Move entries) :
    m.residualCapacity = entryResidualCapacity m.entry m.backward := rfl

/-- A successful push decreases the chosen residual orientation by exactly delta. -/
theorem push_residual_decrease (e result : Entry V) (backward : Bool) (delta : Nat)
    (h : pushEntry e backward delta = some result) :
    entryResidualCapacity result backward = entryResidualCapacity e backward - delta := by
  cases backward <;> simp only [pushEntry, Bool.false_eq_true, ite_false, ite_true] at h
  · split at h
    · cases h
      simp only [entryResidualCapacity, Bool.false_eq_true, ite_false]
      omega
    · contradiction
  · split at h
    · cases h
      rfl
    · contradiction

/-- The opposite residual orientation gains exactly delta. -/
theorem push_opposite_residual_increase (e result : Entry V) (backward : Bool) (delta : Nat)
    (h : pushEntry e backward delta = some result) :
    entryResidualCapacity result (!backward) = entryResidualCapacity e (!backward) + delta := by
  have hb := e.bounded
  cases backward <;> simp only [pushEntry, Bool.false_eq_true, ite_false, ite_true] at h
  · split at h
    · cases h
      rfl
    · contradiction
  · split at h
    · cases h
      simp only [Bool.not_true, entryResidualCapacity, Bool.false_eq_true, ite_false]
      omega
    · contradiction

/-- Choosing a bottleneck record makes that exact residual orientation zero. -/
theorem full_push_saturates (e result : Entry V) (backward : Bool)
    (h : pushEntry e backward (entryResidualCapacity e backward) = some result) :
    entryResidualCapacity result backward = 0 := by
  rw [push_residual_decrease e result backward _ h]
  omega

/-- A zero residual orientation can become positive only by a positive push in
its opposite orientation. This is a theorem about the actual update function. -/
theorem residual_revival_requires_reverse (e result : Entry V)
    (direction pushedDirection : Bool) (delta : Nat)
    (h : pushEntry e pushedDirection delta = some result)
    (hzero : entryResidualCapacity e direction = 0)
    (hpos : 0 < entryResidualCapacity result direction) :
    pushedDirection = !direction ∧ 0 < delta := by
  by_cases heq : pushedDirection = direction
  · subst pushedDirection
    rw [push_residual_decrease e result direction delta h, hzero] at hpos
    omega
  · have hop : pushedDirection = !direction := by
      cases pushedDirection <;> cases direction <;> simp_all
    refine ⟨hop, ?_⟩
    have hinc := push_opposite_residual_increase e result pushedDirection delta h
    have hnot : (!pushedDirection) = direction := by rw [hop]; simp
    rw [hnot, hzero] at hinc
    omega


/-- Accepted indexed updates preserve the list length exactly. -/
theorem augment_at_length (entries result : List (Entry V)) (i : Nat)
    (backward : Bool) (delta : Nat)
    (h : augmentAt entries i backward delta = some result) :
    result.length = entries.length := by
  have hn := congrArg List.length (augment_at_network entries result i backward delta h)
  simpa [network] using hn

/-- The selected record is exactly the successfully pushed original record. -/
theorem augment_at_selected_get (entries result : List (Entry V)) (i : Nat)
    (e : Entry V) (backward : Bool) (delta : Nat)
    (he : entries[i]? = some e)
    (h : augmentAt entries i backward delta = some result) :
    ∃ e', pushEntry e backward delta = some e' ∧ result[i]? = some e' := by
  induction entries generalizing i result with
  | nil => simp at he
  | cons a es ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst a
      cases hp : pushEntry e backward delta with
      | none => simp [augmentAt, hp] at h
      | some e' =>
        simp only [augmentAt, hp, Option.map_some, Option.some.injEq] at h
        subst result
        exact ⟨e', rfl, rfl⟩
    | succ i =>
      cases hu : augmentAt es i backward delta with
      | none => simp [augmentAt, hu] at h
      | some es' =>
        simp only [augmentAt, hu, Option.map_some, Option.some.injEq] at h
        subst result
        obtain ⟨e', hp, hg⟩ := ih es' i he hu
        exact ⟨e', hp, hg⟩

/-- Every indexed record keeps its original arc under an actual accepted update. -/
theorem augment_at_entry_network (entries result : List (Entry V)) (i j : Nat)
    (e : Entry V) (backward : Bool) (delta : Nat)
    (he : entries[j]? = some e)
    (h : augmentAt entries i backward delta = some result) :
    ∃ e', result[j]? = some e' ∧ e'.arc = e.arc := by
  by_cases hji : j = i
  · subst j
    obtain ⟨e', hp, hg⟩ := augment_at_selected_get entries result i e backward delta he h
    exact ⟨e', hg, push_entry_network e e' backward delta hp⟩
  · exact ⟨e, (augment_at_other_get entries result i j backward delta hji h).trans he, rfl⟩

/-- Every record position survives a complete actual augmentation trace. -/
theorem augment_trace_entry_network (delta : Nat) (entries result : List (Entry V))
    (u v : V) (i : Nat) (e : Entry V) (he : entries[i]? = some e)
    (h : AugmentTrace delta entries u result v) :
    ∃ e', result[i]? = some e' ∧ e'.arc = e.arc := by
  induction h generalizing e with
  | refl => exact ⟨e, he, rfl⟩
  | @step entries middle result u v w j backward a _ _ _ hp _ ih =>
    obtain ⟨e', hg, hn⟩ := augment_at_entry_network entries middle j i e backward delta he hp
    obtain ⟨e'', hr, hn'⟩ := ih e' hg
    exact ⟨e'', hr, hn'.trans hn⟩

/-- The original endpoints of a move are unchanged whenever its arc is unchanged. -/
theorem same_arc_move_endpoints (e e' : Entry V) (direction : Bool)
    (h : e'.arc = e.arc) :
    moveTail e' direction = moveTail e direction ∧
    moveHead e' direction = moveHead e direction := by
  cases direction <;> simp [moveTail, moveHead, h]

/-- A residual direction that revives during a tight actual trace has the reverse
orientation tight for that trace's fixed labels. -/
theorem tight_trace_revival_reverse_tight (d : V → Nat) (delta : Nat)
    (entries result : List (Entry V)) (u v : V) (i : Nat)
    (e e' : Entry V) (direction : Bool)
    (he : entries[i]? = some e) (he' : result[i]? = some e')
    (hzero : entryResidualCapacity e direction = 0)
    (hpos : 0 < entryResidualCapacity e' direction)
    (h : TightAugmentTrace d delta entries u result v) :
    d (moveTail e direction) = d (moveHead e direction) + 1 := by
  induction h generalizing e with
  | refl =>
    have heq : e = e' := Option.some.inj (he.symm.trans he')
    subst e'
    omega
  | @step entries middle result u v w j backward a ha ht hh hp hti _ ih =>
    by_cases hji : i = j
    · subst j
      have hea : a = e := Option.some.inj (ha.symm.trans he)
      subst a
      obtain ⟨em, hpush, hget⟩ := augment_at_selected_get entries middle i e backward delta he hp
      by_cases hm : 0 < entryResidualCapacity em direction
      · have hrev := residual_revival_requires_reverse e em direction backward delta hpush hzero hm
        rw [hrev.1] at ht hh
        cases direction <;> simp only [Bool.not_false, Bool.not_true, moveTail, moveHead,
          Bool.false_eq_true, ite_false, ite_true] at ht hh ⊢
        · simpa [ht, hh] using hti
        · simpa [ht, hh] using hti
      · have hzm : entryResidualCapacity em direction = 0 := by omega
        have hrec := ih em hget he' hzm
        have hend := same_arc_move_endpoints e em direction
          (push_entry_network e em backward delta hpush)
        simpa only [hend.1, hend.2] using hrec
    · have hmget : middle[i]? = some e :=
        (augment_at_other_get entries middle j i backward delta hji hp).trans he
      exact ih e hmget he' hzero

/-- A run of actual augmentations, each tight for its own pre-update shortest labels. -/
inductive ShortestAugmentRun {n : Nat} (s t : Fin n) :
    List (Entry (Fin n)) → List (Entry (Fin n)) → Prop
  | refl (entries : List (Entry (Fin n))) : ShortestAugmentRun s t entries entries
  | step {entries middle result : List (Entry (Fin n))} (delta : Nat)
      (trace : TightAugmentTrace (shortestDistance entries s) delta entries s middle t)
      (rest : ShortestAugmentRun s t middle result) : ShortestAugmentRun s t entries result

/-- Distance monotonicity composes across any finite run, including arbitrary ties. -/
theorem shortest_run_distance_mono {n : Nat} (s t v : Fin n)
    (entries result : List (Entry (Fin n))) (h : ShortestAugmentRun s t entries result) :
    shortestDistance entries s v ≤ shortestDistance result s v := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step entries middle result delta ht _ ih =>
    have hstep := shortest_distance_nondecreasing delta entries middle s t v ht
    omega


/-- Concatenation of actual shortest-augmentation runs. -/
theorem shortest_run_trans {n : Nat} (s t : Fin n)
    (first middle result : List (Entry (Fin n)))
    (h₁ : ShortestAugmentRun s t first middle)
    (h₂ : ShortestAugmentRun s t middle result) :
    ShortestAugmentRun s t first result := by
  induction h₁ with
  | refl => exact h₂
  | step delta trace _ ih => exact .step delta trace (ih h₂)

/-- Original record positions and endpoints persist across any actual run. -/
theorem shortest_run_entry_network {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (i : Nat) (e : Entry (Fin n))
    (he : entries[i]? = some e) (h : ShortestAugmentRun s t entries result) :
    ∃ e', result[i]? = some e' ∧ e'.arc = e.arc := by
  induction h generalizing e with
  | refl => exact ⟨e, he, rfl⟩
  | @step entries middle result delta ht _ ih =>
    obtain ⟨em, hm, ha⟩ := augment_trace_entry_network delta entries middle s t i e he
      (tight_trace_augmentation _ _ _ _ _ _ ht)
    obtain ⟨er, hr, har⟩ := ih em hm
    exact ⟨er, hr, har.trans ha⟩

/-- If a zero residual orientation revives over a run, its final tail label is
at least one larger than its initial head label. The needed reverse event is
derived from actual record updates, rather than assumed. -/
theorem shortest_run_revival_tail_bound {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (i : Nat)
    (e e' : Entry (Fin n)) (direction : Bool)
    (he : entries[i]? = some e) (he' : result[i]? = some e')
    (hzero : entryResidualCapacity e direction = 0)
    (hpos : 0 < entryResidualCapacity e' direction)
    (h : ShortestAugmentRun s t entries result) :
    shortestDistance entries s (moveHead e direction) + 1 ≤
      shortestDistance result s (moveTail e direction) := by
  induction h generalizing e with
  | refl =>
    have heq : e = e' := Option.some.inj (he.symm.trans he')
    subst e'
    omega
  | @step entries middle result delta ht hrest ih =>
    obtain ⟨em, hm, ha⟩ := augment_trace_entry_network delta entries middle s t i e he
      (tight_trace_augmentation _ _ _ _ _ _ ht)
    have hend := same_arc_move_endpoints e em direction ha
    by_cases hmpos : 0 < entryResidualCapacity em direction
    · have hrev := tight_trace_revival_reverse_tight (shortestDistance entries s)
        delta entries middle s t i e em direction he hm hzero hmpos ht
      have hmono := shortest_run_distance_mono s t (moveTail e direction)
        entries result (.step delta ht hrest)
      omega
    · have hzm : entryResidualCapacity em direction = 0 := by omega
      have hrec := ih em hm he' hzm
      rw [hend.1, hend.2] at hrec
      have hmono := shortest_distance_nondecreasing delta entries middle s t
        (moveHead e direction) ht
      omega

/-- Repeating a critical original record in the same orientation forces a +2
increase in its tail distance. Saturation, subsequent revival, and record
identity are explicit actual-update facts. No reverse-event oracle is assumed. -/
theorem critical_record_recurrence {n : Nat} (s t : Fin n)
    (first afterCritical later : List (Entry (Fin n))) (delta i : Nat)
    (e ea el : Entry (Fin n)) (direction : Bool)
    (he : first[i]? = some e) (hea : afterCritical[i]? = some ea)
    (hel : later[i]? = some el)
    (hfirst : TightAugmentTrace (shortestDistance first s) delta first s afterCritical t)
    (hrest : ShortestAugmentRun s t afterCritical later)
    (htight : TightMove e direction (shortestDistance first s))
    (hzero : entryResidualCapacity ea direction = 0)
    (hpos : 0 < entryResidualCapacity el direction) :
    shortestDistance first s (moveTail e direction) + 2 ≤
      shortestDistance later s (moveTail e direction) := by
  obtain ⟨em, hm, ha⟩ := augment_trace_entry_network delta first afterCritical s t i e he
    (tight_trace_augmentation _ _ _ _ _ _ hfirst)
  have heq : em = ea := Option.some.inj (hm.symm.trans hea)
  subst em
  have hend := same_arc_move_endpoints e ea direction ha
  have hrev := shortest_run_revival_tail_bound s t afterCritical later i ea el direction
    hea hel hzero hpos hrest
  rw [hend.1, hend.2] at hrev
  have hmono := shortest_distance_nondecreasing delta first afterCritical s t
    (moveHead e direction) hfirst
  unfold TightMove at htight
  omega

/-- A shortest-tight orientation has a finite tail label, bounded by n. -/
theorem shortest_tight_tail_label_bound {n : Nat} (s : Fin n)
    (entries : List (Entry (Fin n))) (e : Entry (Fin n)) (direction : Bool)
    (htight : TightMove e direction (shortestDistance entries s)) :
    shortestDistance entries s (moveTail e direction) ≤ n := by
  have hh := shortest_distance_le_sentinel entries s (moveHead e direction)
  unfold TightMove at htight
  omega

/-- Returning through a reverse tight orientation raises the original tail label
by at least two; all comparisons are actual semantic shortest distances. -/
theorem reverse_tight_step_raises_tail {n : Nat} (s t u v : Fin n)
    (first later : List (Entry (Fin n))) (hrun : ShortestAugmentRun s t first later)
    (hforward : shortestDistance first s v = shortestDistance first s u + 1)
    (hreverse : shortestDistance later s u = shortestDistance later s v + 1) :
    shortestDistance first s u + 2 ≤ shortestDistance later s u := by
  have hv := shortest_run_distance_mono s t v first later hrun
  omega

/-- The same +2 increase persists up to any later critical occurrence. -/
theorem critical_recurrence_after_reverse {n : Nat} (s t u v : Fin n)
    (first reverse later : List (Entry (Fin n)))
    (hrun1 : ShortestAugmentRun s t first reverse)
    (hrun2 : ShortestAugmentRun s t reverse later)
    (hforward : shortestDistance first s v = shortestDistance first s u + 1)
    (hreverse : shortestDistance reverse s u = shortestDistance reverse s v + 1) :
    shortestDistance first s u + 2 ≤ shortestDistance later s u := by
  have hraise := reverse_tight_step_raises_tail s t u v first reverse hrun1 hforward hreverse
  have hmono := shortest_run_distance_mono s t u reverse later hrun2
  omega

/-- Successive critical-label occurrences grow by at least two. -/
inductive SeparatedLabels : List Nat → Prop
  | nil : SeparatedLabels []
  | single (a : Nat) : SeparatedLabels [a]
  | cons (a b : Nat) (xs : List Nat) (gap : a+2 ≤ b)
      (tail : SeparatedLabels (b::xs)) : SeparatedLabels (a::b::xs)

private theorem separated_labels_span (a : Nat) (xs : List Nat)
    (h : SeparatedLabels (a::xs)) (bound : Nat) (hb : ∀ v ∈ a::xs, v ≤ bound) :
    a + 2 * xs.length ≤ bound := by
  induction xs generalizing a with
  | nil => exact hb a (by simp)
  | cons b xs ih =>
    cases h with
    | cons a b xs hgap htail =>
      have ht := ih b htail (fun v hv => hb v (by simp [hv]))
      simp only [List.length_cons]
      omega

/-- A fixed directed record orientation has at most O(n) critical labels once
its successive events have been connected by the proved +2 recurrence. -/
theorem separated_labels_count (xs : List Nat) (bound : Nat)
    (h : SeparatedLabels xs) (hb : ∀ v ∈ xs, v ≤ bound) :
    xs.length ≤ bound+1 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    have hs := separated_labels_span a xs h bound hb
    simp only [List.length_cons]
    omega

end Flow
end Paper2
