import Paper2.FlowPathAugmentation

/-!
A shortest residual path has tight distance labels and distinct original arc
indices. Its executable bottleneck augmentation is therefore accepted and
preserves the distance potential. Path existence is proved from the semantic
shortest-walk theorem; efficient queue-based path extraction remains separate.
-/

namespace Paper2
namespace Flow

def TightIndexedPath {entries : List (Entry V)} (d : V → Nat)
    (ms : List (Move entries)) : Prop := ∀ m ∈ ms, TightMove m.entry m.backward d

theorem potential_indexed_path_bound {entries : List (Entry V)} {u v : V}
    {ms : List (Move entries)} (d : V → Nat) (hd : ResidualPotential entries d)
    (hp : IndexedPath entries u ms v) : d v ≤ d u + ms.length := by
  induction hp with
  | nil => simp
  | cons m hv ht _ ih =>
    have hs := hd m.tail m.head (valid_move_residual_step m hv)
    rw [ht] at hs
    simp only [List.length_cons]
    omega

/-- Attaining the potential difference forces every path step to be tight. -/
theorem indexed_path_tight_of_attains {entries : List (Entry V)} {u v : V}
    {ms : List (Move entries)} (d : V → Nat) (hd : ResidualPotential entries d)
    (hp : IndexedPath entries u ms v) (heq : d v = d u + ms.length) :
    TightIndexedPath d ms := by
  induction hp with
  | nil => intro m hm; simp at hm
  | @cons u v ms m hv ht hpath ih =>
    have htail := potential_indexed_path_bound d hd hpath
    have hstep := hd m.tail m.head (valid_move_residual_step m hv)
    rw [ht] at hstep
    have hlen : (m :: ms).length = ms.length + 1 := rfl
    have hmove : d m.head = d u + 1 := by omega
    have hrest : d v = d m.head + ms.length := by omega
    have hti := ih hrest
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a
      change d m.head = d m.tail + 1
      rw [ht]
      exact hmove
    · exact hti a h

private theorem tight_same_index_tail_rank {entries : List (Entry V)}
    (d : V → Nat) (a b : Move entries) (ha : TightMove a.entry a.backward d)
    (hb : TightMove b.entry b.backward d) (hi : a.index.val = b.index.val) :
    d a.tail = d b.tail := by
  have hidx : a.index = b.index := Fin.ext hi
  have he : a.entry = b.entry := by unfold Move.entry; rw [hidx]
  cases hba : a.backward <;> cases hbb : b.backward <;>
    simp only [TightMove, moveTail, moveHead, hba, hbb, Bool.false_eq_true, ite_false, ite_true] at ha hb
  · simp [Move.tail, moveTail, hba, hbb, he]
  · rw [he] at ha
    omega
  · rw [he] at ha
    omega
  · simp [Move.tail, moveTail, hba, hbb, he]

theorem tight_path_member_tail_bound {entries : List (Entry V)} {u v : V}
    {ms : List (Move entries)} (d : V → Nat) (hp : IndexedPath entries u ms v)
    (htight : TightIndexedPath d ms) (a : Move entries) (ha : a ∈ ms) : d u ≤ d a.tail := by
  induction hp with
  | nil => simp at ha
  | cons m _ ht _ ih =>
    have hm := htight m (by simp)
    change d m.head = d m.tail + 1 at hm
    rcases List.mem_cons.mp ha with h | h
    · subst a; rw [ht]; exact Nat.le_refl _
    · have htail := ih (fun b hb => htight b (by simp [hb])) h
      rw [ht] at hm
      omega

/-- Strictly increasing shortest labels prohibit repeated original arc indices,
including use of the opposite orientation of the same record. -/
theorem tight_path_indices_nodup {entries : List (Entry V)} {u v : V}
    {ms : List (Move entries)} (d : V → Nat) (hp : IndexedPath entries u ms v)
    (htight : TightIndexedPath d ms) : (ms.map (fun m => m.index.val)).Nodup := by
  induction hp with
  | nil => simp
  | @cons u v ms m hv ht hpath ih =>
    have htail : TightIndexedPath d ms := fun a ha => htight a (by simp [ha])
    have hm := htight m (by simp)
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
      have hrank := tight_same_index_tail_rank d a m (htail a ha) hm heq
      have hbound := tight_path_member_tail_bound d hpath htail a ha
      change d m.head = d m.tail + 1 at hm
      omega
    · exact ih htail

theorem shortest_indexed_path_tight {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (ms : List (Move entries)) (hp : IndexedPath entries s ms t)
    (hshort : ShortestResidualWalk entries s ms.length t) :
    TightIndexedPath (shortestDistance entries s) ms := by
  have hr := residual_walk_reachable entries s t ms.length hshort.1
  have hd := (shortest_distance_reachable entries s t hr).2
  have hlen := shortest_walk_length_unique entries s t ms.length (shortestDistance entries s t) hshort hd
  apply indexed_path_tight_of_attains _ (shortest_distance_potential entries s) hp
  rw [shortest_distance_source]
  omega

/-- Every reachable target has an indexed shortest path with distinct record indices. -/
theorem shortest_indexed_path_exists {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hr : ResidualReach entries s t) :
    ∃ ms : List (Move entries), IndexedPath entries s ms t ∧
      ms.length = shortestDistance entries s t ∧
      TightIndexedPath (shortestDistance entries s) ms ∧
      (ms.map (fun m => m.index.val)).Nodup := by
  have hshort := (shortest_distance_reachable entries s t hr).2
  obtain ⟨ms, hp, hlen⟩ := residual_walk_has_indexed_path entries s t _ hshort.1
  have hs : ShortestResidualWalk entries s ms.length t := by rw [hlen]; exact hshort
  have ht := shortest_indexed_path_tight entries s t ms hp hs
  exact ⟨ms, hp, hlen, ht, tight_path_indices_nodup _ hp ht⟩

private theorem tight_path_augmentation_from_agreement {original : List (Entry V)}
    (current : List (Entry V)) (u v : V) (ms : List (Move original))
    (delta : Nat) (d : V → Nat) (hp : IndexedPath original u ms v)
    (hnd : (ms.map (fun m => m.index.val)).Nodup)
    (hfit : ∀ m ∈ ms, delta ≤ m.residualCapacity)
    (hagree : ∀ m ∈ ms, current[m.index.val]? = some m.entry)
    (htight : TightIndexedPath d ms) :
    ∃ result, augmentPath current ms delta = some result ∧
      TightAugmentTrace d delta current u result v := by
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
      (fun a ha => hfit a (by simp [ha])) hrest (fun a ha => htight a (by simp [ha]))
    refine ⟨result, ?_, ?_⟩
    · simp [augmentPath, hupdate, hresult]
    · apply TightAugmentTrace.step m.index.val m.backward m.entry hget ht rfl hupdate
      · have hm := htight m (by simp)
        change d m.head = d m.tail + 1 at hm
        rw [ht] at hm
        exact hm
      · exact htrace

theorem tight_indexed_path_augmentation {entries : List (Entry V)} (u v : V)
    (ms : List (Move entries)) (d : V → Nat) (hp : IndexedPath entries u ms v)
    (htight : TightIndexedPath d ms) :
    ∃ result, augmentPath entries ms (bottleneck ms) = some result ∧
      TightAugmentTrace d (bottleneck ms) entries u result v := by
  exact tight_path_augmentation_from_agreement entries u v ms (bottleneck ms) d hp
    (tight_path_indices_nodup d hp htight) (fun m hm => bottleneck_le_move ms m hm)
    (fun m _ => move_entry_get m) htight

/-- Every residual source/sink path permits an actual shortest bottleneck augmentation.
No shortest-path oracle, conservation theorem or distance monotonicity is assumed. -/
theorem shortest_augmentation_exists {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hst : s ≠ t) (hc : Conserved entries s t)
    (hr : ResidualReach entries s t) :
    ∃ (ms : List (Move entries)) (result : List (Entry (Fin n))),
      IndexedPath entries s ms t ∧ ms.length = shortestDistance entries s t ∧
      0 < bottleneck ms ∧ augmentPath entries ms (bottleneck ms) = some result ∧
      TightAugmentTrace (shortestDistance entries s) (bottleneck ms) entries s result t ∧
      network result = network entries ∧ Conserved result s t ∧
      divergence entries s < divergence result s ∧
      ∀ v, shortestDistance entries s v ≤ shortestDistance result s v := by
  obtain ⟨ms, hp, hlen, htight, _⟩ := shortest_indexed_path_exists entries s t hr
  obtain ⟨result, hresult, ht⟩ := tight_indexed_path_augmentation s t ms _ hp htight
  have haug := tight_trace_augmentation _ _ _ _ _ _ ht
  have hpos := bottleneck_pos ms (indexed_path_moves_valid hp)
  refine ⟨ms, result, hp, hlen, hpos, hresult, ht,
    augment_trace_network _ _ _ _ _ haug, augment_trace_conserved _ _ _ s t hc haug,
    augment_trace_strict_value _ hpos _ _ s t hst haug, ?_⟩
  intro v
  exact shortest_distance_nondecreasing _ _ _ s t v ht

end Flow
end Paper2
