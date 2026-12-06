import Paper2.FlowMoves
import Paper2.FlowDistances

/-!
Indexed residual paths and their actual capacity-checked augmentation. Every
record index in a path is used at most once; this will be supplied by the simple
shortest-path search. The routine and the proof preserve the original network.
-/

namespace Paper2
namespace Flow

inductive IndexedPath (entries : List (Entry V)) : V → List (Move entries) → V → Prop
  | nil (v : V) : IndexedPath entries v [] v
  | cons {u v : V} {ms : List (Move entries)} (m : Move entries)
      (valid : m.Valid) (tail : m.tail = u) (rest : IndexedPath entries m.head ms v) :
      IndexedPath entries u (m :: ms) v

theorem indexed_path_append {entries : List (Entry V)} {u v w : V}
    {as bs : List (Move entries)} (ha : IndexedPath entries u as v)
    (hb : IndexedPath entries v bs w) : IndexedPath entries u (as ++ bs) w := by
  induction ha with
  | nil => exact hb
  | cons m hv ht _ ih => exact .cons m hv ht (ih hb)

private theorem prepend_walk_step (entries : List (Entry V)) (u v w : V) (k : Nat)
    (hs : ResidualStep entries u v) (hw : ResidualWalk entries v k w) :
    ResidualWalk entries u (k+1) w := by
  induction hw with
  | zero => exact .step .zero hs
  | step _ hstep ih => exact .step ih hstep

theorem indexed_path_walk {entries : List (Entry V)} {u v : V}
    {ms : List (Move entries)} (h : IndexedPath entries u ms v) :
    ResidualWalk entries u ms.length v := by
  induction h with
  | nil => exact .zero
  | cons m hv ht _ ih =>
    have hs := valid_move_residual_step m hv
    rw [ht] at hs
    exact prepend_walk_step _ _ _ _ _ hs ih

theorem residual_walk_has_indexed_path (entries : List (Entry V)) (u v : V) (k : Nat)
    (h : ResidualWalk entries u k v) :
    ∃ ms : List (Move entries), IndexedPath entries u ms v ∧ ms.length = k := by
  induction h with
  | zero => exact ⟨[], .nil _, rfl⟩
  | @step k w v _ hs ih =>
    obtain ⟨ms, hp, hl⟩ := ih
    obtain ⟨m, hm, ht, hh⟩ := residual_step_has_move entries w v hs
    have hlast : IndexedPath entries w [m] v := by
      apply IndexedPath.cons m hm ht
      rw [hh]
      exact .nil _
    exact ⟨ms ++ [m], indexed_path_append hp hlast, by simp [hl]⟩

theorem indexed_path_moves_valid {entries : List (Entry V)} {u v : V}
    {ms : List (Move entries)} (h : IndexedPath entries u ms v) :
    ∀ m ∈ ms, m.Valid := by
  induction h with
  | nil => simp
  | cons m hv _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with heq | ha
    · subst a; exact hv
    · exact ih a ha

theorem move_capacity_le_total {entries : List (Entry V)} (m : Move entries) :
    m.residualCapacity ≤ capacitySum (network entries) := by
  have he := move_entry_mem m
  cases hb : m.backward with
  | false =>
    have hmem : forwardResidual m.entry ∈ residualArcs entries := by
      apply List.mem_flatMap.mpr
      exact ⟨m.entry, he, by simp⟩
    have hc := residual_capacity_le_total entries _ hmem
    simpa [Move.residualCapacity, forwardResidual, hb] using hc
  | true =>
    have hmem : reverseResidual m.entry ∈ residualArcs entries := by
      apply List.mem_flatMap.mpr
      exact ⟨m.entry, he, by simp⟩
    have hc := residual_capacity_le_total entries _ hmem
    simpa [Move.residualCapacity, reverseResidual, hb] using hc

def bottleneck {entries : List (Entry V)} : List (Move entries) → Nat
  | [] => capacitySum (network entries) + 1
  | m :: ms => min m.residualCapacity (bottleneck ms)

theorem bottleneck_pos {entries : List (Entry V)} (ms : List (Move entries))
    (hv : ∀ m ∈ ms, m.Valid) : 0 < bottleneck ms := by
  induction ms with
  | nil => simp [bottleneck]
  | cons m ms ih =>
    have hm := hv m (by simp)
    have ht := ih (fun a ha => hv a (by simp [ha]))
    unfold Move.Valid at hm
    simp only [bottleneck]
    omega

theorem bottleneck_le_move {entries : List (Entry V)} (ms : List (Move entries))
    (m : Move entries) (hm : m ∈ ms) : bottleneck ms ≤ m.residualCapacity := by
  induction ms with
  | nil => simp at hm
  | cons a as ih =>
    rcases List.mem_cons.mp hm with heq | hm
    · subst m; exact Nat.min_le_left _ _
    · have ht := ih hm
      simp only [bottleneck]
      omega

/-- A nonempty path has an actual critical record attaining its bottleneck. -/
theorem bottleneck_attained {entries : List (Entry V)} (ms : List (Move entries))
    (hne : ms ≠ []) : ∃ m ∈ ms, bottleneck ms = m.residualCapacity := by
  induction ms with
  | nil => exact False.elim (hne rfl)
  | cons m ms ih =>
    by_cases h : m.residualCapacity ≤ bottleneck ms
    · exact ⟨m, by simp, Nat.min_eq_left h⟩
    · have htail : ms ≠ [] := by
        intro heq
        subst ms
        have hb := move_capacity_le_total m
        simp only [bottleneck] at h
        omega
      obtain ⟨a, ha, heq⟩ := ih htail
      refine ⟨a, by simp [ha], ?_⟩
      simp only [bottleneck]
      rw [Nat.min_eq_right (by omega), heq]

/-- Updating one original record leaves every different record lookup unchanged. -/
theorem augment_at_other_get (entries result : List (Entry V)) (i j : Nat)
    (backward : Bool) (delta : Nat) (hne : j ≠ i)
    (h : augmentAt entries i backward delta = some result) : result[j]? = entries[j]? := by
  induction entries generalizing i j result with
  | nil => simp [augmentAt] at h
  | cons e es ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j =>
        cases hp : pushEntry e backward delta with
        | none => simp [augmentAt, hp] at h
        | some e' =>
          simp only [augmentAt, hp, Option.map_some, Option.some.injEq] at h
          subst result
          rfl
    | succ i =>
      cases hp : augmentAt es i backward delta with
      | none => simp [augmentAt, hp] at h
      | some es' =>
        simp only [augmentAt, hp, Option.map_some, Option.some.injEq] at h
        subst result
        cases j with
        | zero => rfl
        | succ j => exact ih es' i j (by omega) hp

def augmentPath {original : List (Entry V)} :
    List (Entry V) → List (Move original) → Nat → Option (List (Entry V))
  | current, [], _ => some current
  | current, m :: ms, delta =>
      (augmentAt current m.index.val m.backward delta).bind fun next => augmentPath next ms delta

private theorem path_augmentation_from_agreement {original : List (Entry V)}
    (current : List (Entry V)) (u v : V) (ms : List (Move original)) (delta : Nat)
    (hp : IndexedPath original u ms v)
    (hnd : (ms.map (fun m => m.index.val)).Nodup)
    (hfit : ∀ m ∈ ms, delta ≤ m.residualCapacity)
    (hagree : ∀ m ∈ ms, current[m.index.val]? = some m.entry) :
    ∃ result, augmentPath current ms delta = some result ∧ AugmentTrace delta current u result v := by
  induction hp generalizing current with
  | nil v => exact ⟨current, rfl, .refl _ _⟩
  | @cons u v ms m hv ht hpath ih =>
    have hnode := List.nodup_cons.mp hnd
    have hmfit := hfit m (by simp)
    have hget := hagree m (by simp)
    obtain ⟨e', hpush⟩ := push_entry_exists m.entry m.backward delta hmfit
    obtain ⟨middle, hupdate⟩ := augment_at_exists_of_entry current m.index.val m.entry e'
      m.backward delta hget hpush
    have hrest : ∀ a ∈ ms, middle[a.index.val]? = some a.entry := by
      intro a ha
      have hne : a.index.val ≠ m.index.val := by
        intro heq
        apply hnode.1
        exact List.mem_map.mpr ⟨a, ha, heq⟩
      rw [augment_at_other_get current middle m.index.val a.index.val m.backward delta hne hupdate]
      exact hagree a (by simp [ha])
    obtain ⟨result, hresult, htrace⟩ := ih middle hnode.2
      (fun a ha => hfit a (by simp [ha])) hrest
    refine ⟨result, ?_, ?_⟩
    · simp [augmentPath, hupdate, hresult]
    · exact .step m.index.val m.backward m.entry hget ht rfl hupdate htrace

/-- A path with distinct original arc indices can be augmented by its bottleneck. -/
theorem indexed_path_augmentation_exists {entries : List (Entry V)} (u v : V)
    (ms : List (Move entries)) (hp : IndexedPath entries u ms v)
    (hnd : (ms.map (fun m => m.index.val)).Nodup) :
    ∃ result, augmentPath entries ms (bottleneck ms) = some result ∧
      AugmentTrace (bottleneck ms) entries u result v := by
  exact path_augmentation_from_agreement entries u v ms (bottleneck ms) hp hnd
    (fun m hm => bottleneck_le_move ms m hm) (fun m _ => move_entry_get m)

/-- The path routine preserves capacities and conservation and raises source value. -/
theorem indexed_source_path_augmentation {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (hc : Conserved entries s t) (ms : List (Move entries))
    (hp : IndexedPath entries s ms t) (hnd : (ms.map (fun m => m.index.val)).Nodup) :
    ∃ result, augmentPath entries ms (bottleneck ms) = some result ∧
      network result = network entries ∧ Conserved result s t ∧
      divergence entries s < divergence result s := by
  obtain ⟨result, hr, ht⟩ := indexed_path_augmentation_exists s t ms hp hnd
  have hpos := bottleneck_pos ms (indexed_path_moves_valid hp)
  exact ⟨result, hr, augment_trace_network _ _ _ _ _ ht,
    augment_trace_conserved _ _ _ s t hc ht,
    augment_trace_strict_value _ hpos _ _ s t hst ht⟩

end Flow
end Paper2
