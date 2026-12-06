import Paper2.FlowTermination

/-!
A support-dimensional bound on actual shortest bottleneck augmentations.
Critical events retain their original record index, orientation, and shortest
label. Their injectivity follows from the actual-update +2 recurrence.
This counts augmentations; it does not assert a queue-search operation bound.
-/

namespace Paper2
namespace Flow

/-- A path update leaves a record untouched when that index is absent. -/
theorem augment_path_other_get {original : List (Entry V)}
    (current result : List (Entry V)) (ms : List (Move original)) (delta i : Nat)
    (habsent : ∀ m ∈ ms, m.index.val ≠ i)
    (h : augmentPath current ms delta = some result) :
    result[i]? = current[i]? := by
  induction ms generalizing current with
  | nil => simp only [augmentPath, Option.some.injEq] at h; subst result; rfl
  | cons m ms ih =>
    cases hu : augmentAt current m.index.val m.backward delta with
    | none => simp [augmentPath, hu] at h
    | some middle =>
      simp only [augmentPath, hu, Option.bind_some] at h
      have ht := ih middle (fun a ha => habsent a (by simp [ha])) h
      exact ht.trans (augment_at_other_get current middle m.index.val i m.backward delta
        (Ne.symm (habsent m (by simp))) hu)

/-- With distinct indices, the final selected record is exactly its one push;
all remaining path updates preserve it. -/
theorem augment_path_selected_push {original : List (Entry V)}
    (current result : List (Entry V)) (ms : List (Move original)) (delta : Nat)
    (m : Move original) (hm : m ∈ ms)
    (hnd : (ms.map (fun a => a.index.val)).Nodup)
    (hagree : ∀ a ∈ ms, current[a.index.val]? = some a.entry)
    (h : augmentPath current ms delta = some result) :
    ∃ e', pushEntry m.entry m.backward delta = some e' ∧
      result[m.index.val]? = some e' := by
  induction ms generalizing current with
  | nil => simp at hm
  | cons a ms ih =>
    have hnode := List.nodup_cons.mp hnd
    cases hu : augmentAt current a.index.val a.backward delta with
    | none => simp [augmentPath, hu] at h
    | some middle =>
      simp only [augmentPath, hu, Option.bind_some] at h
      rcases List.mem_cons.mp hm with hma | hm
      · subst m
        obtain ⟨e', hp, hg⟩ := augment_at_selected_get current middle a.index.val
          a.entry a.backward delta (hagree a (by simp)) hu
        have hrest : ∀ b ∈ ms, b.index.val ≠ a.index.val := by
          intro b hb heq
          exact hnode.1 (List.mem_map.mpr ⟨b, hb, heq⟩)
        have hpres := augment_path_other_get middle result ms delta a.index.val hrest h
        exact ⟨e', hp, hpres.trans hg⟩
      · have hrest : ∀ b ∈ ms, middle[b.index.val]? = some b.entry := by
          intro b hb
          have hne : b.index.val ≠ a.index.val := by
            intro heq
            exact hnode.1 (List.mem_map.mpr ⟨b, hb, heq⟩)
          rw [augment_at_other_get current middle a.index.val b.index.val a.backward delta hne hu]
          exact hagree b (by simp [hb])
        exact ih middle hm hnode.2 hrest h

/-- Every bottleneck-attaining move becomes zero in the final actual augmented
network, since a shortest path never revisits that original record index. -/
theorem shortest_path_critical_saturated {n : Nat}
    (entries result : List (Entry (Fin n))) (s t : Fin n)
    (ms : List (Move entries)) (hp : IndexedPath entries s ms t)
    (hshort : ms.length = shortestDistance entries s t)
    (hupdate : augmentPath entries ms (bottleneck ms) = some result)
    (m : Move entries) (hm : m ∈ ms) (hcritical : bottleneck ms = m.residualCapacity) :
    ∃ e', result[m.index.val]? = some e' ∧ e'.arc = m.entry.arc ∧
      entryResidualCapacity e' m.backward = 0 := by
  have hr := residual_walk_reachable entries s t ms.length (indexed_path_walk hp)
  have hs : ShortestResidualWalk entries s ms.length t := by
    rw [hshort]
    exact (shortest_distance_reachable entries s t hr).2
  have ht := shortest_indexed_path_tight entries s t ms hp hs
  have hnd := tight_path_indices_nodup _ hp ht
  obtain ⟨e', hpush, hget⟩ := augment_path_selected_push entries result ms (bottleneck ms)
    m hm hnd (fun a _ => move_entry_get a) hupdate
  have hn := push_entry_network m.entry e' m.backward (bottleneck ms) hpush
  rw [hcritical, move_residual_capacity_eq_entry] at hpush
  exact ⟨e', hget, hn, full_push_saturates m.entry e' m.backward hpush⟩


structure CriticalStamp where
  index : Nat
  backward : Bool
  label : Nat
  deriving DecidableEq

noncomputable def moveStamp {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (m : Move entries) : CriticalStamp :=
  ⟨m.index.val, m.backward, shortestDistance entries s m.tail⟩

/-- An actual tight run decorated by one checked saturated record per step.
The decoration is derived below from each shortest bottleneck path. -/
inductive CriticalRun {n : Nat} (s t : Fin n) :
    List (Entry (Fin n)) → List CriticalStamp → List (Entry (Fin n)) → Prop
  | refl (entries : List (Entry (Fin n))) : CriticalRun s t entries [] entries
  | step {entries middle result : List (Entry (Fin n))} {stamps : List CriticalStamp}
      (delta : Nat) (m : Move entries)
      (valid : m.Valid)
      (tight : TightMove m.entry m.backward (shortestDistance entries s))
      (trace : TightAugmentTrace (shortestDistance entries s) delta entries s middle t)
      (afterEntry : Entry (Fin n)) (afterGet : middle[m.index.val]? = some afterEntry)
      (saturated : entryResidualCapacity afterEntry m.backward = 0)
      (rest : CriticalRun s t middle stamps result) :
      CriticalRun s t entries (moveStamp entries s m :: stamps) result

/-- Every actual shortest bottleneck run admits exactly one critical stamp per step. -/
theorem augmenting_run_has_critical_stamps {n : Nat} (s t : Fin n) (hst : s ≠ t)
    (entries result : List (Entry (Fin n))) (k : Nat)
    (h : AugmentingRun s t entries k result) :
    ∃ stamps, CriticalRun s t entries stamps result ∧ stamps.length = k := by
  induction h with
  | refl => exact ⟨[], .refl _, rfl⟩
  | @step entries middle result k path hp hshort _ hupdate ht _ ih =>
    have hne : path ≠ [] := by
      intro heq
      subst path
      cases hp
      exact hst rfl
    obtain ⟨m, hm, hcrit⟩ := bottleneck_attained path hne
    obtain ⟨ea, hea, _, hzero⟩ := shortest_path_critical_saturated entries middle s t
      path hp hshort hupdate m hm hcrit
    have hr := residual_walk_reachable entries s t path.length (indexed_path_walk hp)
    have hsp : ShortestResidualWalk entries s path.length t := by
      rw [hshort]
      exact (shortest_distance_reachable entries s t hr).2
    have htight := shortest_indexed_path_tight entries s t path hp hsp
    have hvalid := indexed_path_moves_valid hp m hm
    obtain ⟨stamps, hstamps, hlen⟩ := ih
    exact ⟨moveStamp entries s m :: stamps,
      .step (bottleneck path) m hvalid (htight m hm) ht ea hea hzero hstamps, by simp [hlen]⟩

/-- Forgetting critical stamps retains the same actual shortest-augmentation run. -/
theorem critical_run_shortest {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (stamps : List CriticalStamp)
    (h : CriticalRun s t entries stamps result) : ShortestAugmentRun s t entries result := by
  induction h with
  | refl => exact .refl _
  | step delta _ _ _ ht _ _ _ _ ih => exact .step delta ht ih

private theorem shortest_run_network {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (h : ShortestAugmentRun s t entries result) :
    network result = network entries := by
  induction h with
  | refl => rfl
  | step delta _ht _ ih =>
    exact ih.trans (augment_trace_network delta _ _ s t (tight_trace_augmentation _ _ _ _ _ _ _ht))

/-- Every stamp refers to a real positive, shortest-tight residual record at a
later state of the same actual run, with its exact shortest tail label. -/
theorem critical_run_stamp_witness {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (stamps : List CriticalStamp)
    (h : CriticalRun s t entries stamps result) (stamp : CriticalStamp) (hm : stamp ∈ stamps) :
    ∃ (before : List (Entry (Fin n))) (e : Entry (Fin n)),
      ShortestAugmentRun s t entries before ∧ before[stamp.index]? = some e ∧
      0 < entryResidualCapacity e stamp.backward ∧
      stamp.label = shortestDistance before s (moveTail e stamp.backward) ∧
      TightMove e stamp.backward (shortestDistance before s) := by
  induction h with
  | refl => simp at hm
  | @step entries middle result stamps delta m hv hti ht ea hea hz _ ih =>
    rcases List.mem_cons.mp hm with hstamp | hm
    · subst stamp
      refine ⟨entries, m.entry, .refl _, move_entry_get m, ?_, rfl, hti⟩
      exact hv
    · obtain ⟨before, e, hrun, hget, hpos, hlabel, htight⟩ := ih hm
      exact ⟨before, e, .step delta ht hrun, hget, hpos, hlabel, htight⟩

/-- Stamp indices and labels are bounded by the original support size and n. -/
theorem critical_run_stamp_bounds {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (stamps : List CriticalStamp)
    (h : CriticalRun s t entries stamps result) (stamp : CriticalStamp) (hm : stamp ∈ stamps) :
    stamp.index < entries.length ∧ stamp.label ≤ n := by
  obtain ⟨before, e, hrun, hget, _, hlabel, htight⟩ :=
    critical_run_stamp_witness s t entries result stamps h stamp hm
  have hi := (List.getElem?_eq_some_iff.mp hget).1
  have hn := congrArg List.length (shortest_run_network s t entries before hrun)
  simp only [network, List.length_map] at hn
  have hl := shortest_tight_tail_label_bound s before e stamp.backward htight
  exact ⟨by omega, by omega⟩


/-- No original record, direction, and shortest tail label can be critical twice
in one actual run. The proof uses saturation followed by actual residual revival. -/
theorem critical_run_stamps_nodup {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (stamps : List CriticalStamp)
    (h : CriticalRun s t entries stamps result) : stamps.Nodup := by
  induction h with
  | refl => simp
  | @step entries middle result stamps delta m hv hti ht ea hea hz hrest ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro hm
    obtain ⟨before, e, hrun, hget, hpos, hlabel, _⟩ :=
      critical_run_stamp_witness s t middle result stamps hrest (moveStamp entries s m) hm
    change before[m.index.val]? = some e at hget
    change 0 < entryResidualCapacity e m.backward at hpos
    change shortestDistance entries s m.tail =
      shortestDistance before s (moveTail e m.backward) at hlabel
    have hrec := critical_record_recurrence s t entries middle before delta m.index.val
      m.entry ea e m.backward (move_entry_get m) hea hget ht hrun hti hz hpos
    obtain ⟨eb, heb, harc⟩ := shortest_run_entry_network s t entries before m.index.val
      m.entry (move_entry_get m) (.step delta ht hrun)
    have heq : eb = e := Option.some.inj (heb.symm.trans hget)
    subst eb
    have hend := (same_arc_move_endpoints m.entry e m.backward harc).1
    rw [hend] at hlabel
    change shortestDistance entries s (moveTail m.entry m.backward) =
      shortestDistance before s (moveTail m.entry m.backward) at hlabel
    omega

/-- Finite counting carrier for original indices, two directions, and labels 0..n. -/
def criticalStampUniverse (edgeCount n : Nat) : List CriticalStamp :=
  (List.range edgeCount).flatMap fun i =>
    [false, true].flatMap fun b =>
      (List.range (n+1)).map fun r => ⟨i, b, r⟩

theorem critical_stamp_mem_universe (stamp : CriticalStamp) (edgeCount n : Nat)
    (hi : stamp.index < edgeCount) (hr : stamp.label ≤ n) :
    stamp ∈ criticalStampUniverse edgeCount n := by
  apply List.mem_flatMap.mpr
  refine ⟨stamp.index, List.mem_range.mpr hi, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨stamp.backward, ?_, ?_⟩
  · cases stamp.backward <;> simp
  · apply List.mem_map.mpr
    exact ⟨stamp.label, List.mem_range.mpr (by omega), by cases stamp; rfl⟩

private theorem flat_map_fixed_length (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hx, ht]
    simp [Nat.add_mul, Nat.add_comm]

theorem critical_stamp_universe_length (edgeCount n : Nat) :
    (criticalStampUniverse edgeCount n).length = edgeCount * (2 * (n+1)) := by
  unfold criticalStampUniverse
  rw [flat_map_fixed_length _ _ (2 * (n+1))]
  · simp
  · intro i _
    simp
    omega

/-- Every critical-decorated actual run has at most 2E(n+1) augmentations,
independent of every numerical capacity. -/
theorem critical_run_count_bound {n : Nat} (s t : Fin n)
    (entries result : List (Entry (Fin n))) (stamps : List CriticalStamp)
    (h : CriticalRun s t entries stamps result) :
    stamps.length ≤ entries.length * (2 * (n+1)) := by
  have hnd := critical_run_stamps_nodup s t entries result stamps h
  have hsub : stamps ⊆ criticalStampUniverse entries.length n := by
    intro stamp hm
    have hb := critical_run_stamp_bounds s t entries result stamps h stamp hm
    exact critical_stamp_mem_universe stamp entries.length n hb.1 hb.2
  have hlen := hnd.length_le_of_subset hsub
  rw [critical_stamp_universe_length] at hlen
  exact hlen

/-- Strongly polynomial augmentation count for the actual shortest bottleneck
run relation, with all critical-event premises derived from its path updates. -/
theorem augmenting_run_support_bound {n : Nat} (s t : Fin n) (hst : s ≠ t)
    (entries result : List (Entry (Fin n))) (k : Nat)
    (h : AugmentingRun s t entries k result) :
    k ≤ entries.length * (2 * (n+1)) := by
  obtain ⟨stamps, hs, hlen⟩ := augmenting_run_has_critical_stamps s t hst entries result k h
  have hb := critical_run_count_bound s t entries result stamps hs
  omega

/-- A terminal exact shortest-augmentation run exists within the support-only
bound. Queue-based path-extraction cost is a separate implementation obligation. -/
theorem terminal_support_bounded_run_exists {n : Nat} (arcs : List (Arc (Fin n)))
    (s t : Fin n) (hst : s ≠ t) :
    ∃ (result : List (Entry (Fin n))) (k : Nat), k ≤ arcs.length * (2 * (n+1)) ∧
      AugmentingRun s t (zeroFlow arcs) k result ∧ network result = arcs ∧
      Conserved result s t ∧ ¬ ResidualReach result s t := by
  obtain ⟨result, k, _, hrun, hn, hc, hno⟩ := terminal_shortest_run_exists arcs s t hst
  have hb := augmenting_run_support_bound s t hst (zeroFlow arcs) result k hrun
  have hz : (zeroFlow arcs).length = arcs.length := by simp [zeroFlow]
  rw [hz] at hb
  exact ⟨result, k, hb, hrun, hn, hc, hno⟩

end Flow
end Paper2
