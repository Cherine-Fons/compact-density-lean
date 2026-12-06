import Paper2.FlowAugmentation

/-!
Length-indexed residual walks, shortest-walk predicates, and the distance
potential preserved by actual indexed augmentations along tight residual moves.
-/

namespace Paper2
namespace Flow

inductive ResidualWalk (entries : List (Entry V)) (s : V) : Nat → V → Prop
  | zero : ResidualWalk entries s 0 s
  | step {k : Nat} {u v : V} : ResidualWalk entries s k u → ResidualStep entries u v →
      ResidualWalk entries s (k+1) v

def ShortestResidualWalk (entries : List (Entry V)) (s : V) (k : Nat) (v : V) : Prop :=
  ResidualWalk entries s k v ∧ ∀ l, ResidualWalk entries s l v → k ≤ l

/-- The triangle inequality on every positive residual step. -/
def ResidualPotential (entries : List (Entry V)) (d : V → Nat) : Prop :=
  ∀ u v, ResidualStep entries u v → d v ≤ d u + 1

/-- Both orientations of one original flow record satisfy the distance inequality. -/
def EntryPotential (e : Entry V) (d : V → Nat) : Prop :=
  (e.amount < e.arc.capacity → d e.arc.head ≤ d e.arc.tail + 1) ∧
  (0 < e.amount → d e.arc.tail ≤ d e.arc.head + 1)

def TightMove (e : Entry V) (backward : Bool) (d : V → Nat) : Prop :=
  d (moveHead e backward) = d (moveTail e backward) + 1

theorem residual_walk_reachable (entries : List (Entry V)) (s v : V) (k : Nat)
    (h : ResidualWalk entries s k v) : ResidualReach entries s v := by
  induction h with
  | zero => exact .source
  | step _ hs ih => exact .next ih hs

theorem residual_reachable_has_walk (entries : List (Entry V)) (s v : V)
    (h : ResidualReach entries s v) : ∃ k, ResidualWalk entries s k v := by
  induction h with
  | source => exact ⟨0, .zero⟩
  | next _ hs ih => obtain ⟨k, hk⟩ := ih; exact ⟨k+1, .step hk hs⟩

/-- A potential with source label zero lower-bounds every walk length. -/
theorem potential_le_walk_length (entries : List (Entry V)) (s v : V) (d : V → Nat)
    (hd : ResidualPotential entries d) (hs : d s = 0) (k : Nat)
    (h : ResidualWalk entries s k v) : d v ≤ k := by
  induction h with
  | zero => omega
  | @step k u v _ hstep ih =>
    have he := hd u v hstep
    omega

/-- A walk attaining a source-zero potential is shortest. -/
theorem walk_attaining_potential_shortest (entries : List (Entry V))
    (s v : V) (d : V → Nat) (hd : ResidualPotential entries d) (hs : d s = 0)
    (hwalk : ResidualWalk entries s (d v) v) :
    ShortestResidualWalk entries s (d v) v := by
  refine ⟨hwalk, ?_⟩
  intro k hk
  exact potential_le_walk_length entries s v d hd hs k hk

/-- A prefix of a shortest walk is shortest; no tie-breaking convention is imposed. -/
theorem shortest_walk_prefix (entries : List (Entry V)) (s u v : V) (k : Nat)
    (hprefix : ResidualWalk entries s k u) (hstep : ResidualStep entries u v)
    (hshort : ShortestResidualWalk entries s (k+1) v) :
    ShortestResidualWalk entries s k u := by
  refine ⟨hprefix, ?_⟩
  intro l hl
  have hle := hshort.2 (l+1) (.step hl hstep)
  omega

/-- A shortest-walk length, once witnessed, is unique. -/
theorem shortest_walk_length_unique (entries : List (Entry V)) (s v : V) (k l : Nat)
    (hk : ShortestResidualWalk entries s k v) (hl : ShortestResidualWalk entries s l v) :
    k = l := by
  have hkl := hk.2 l hl.1
  have hlk := hl.2 k hk.1
  omega

theorem residual_potential_iff_entries (entries : List (Entry V)) (d : V → Nat) :
    ResidualPotential entries d ↔ ∀ e ∈ entries, EntryPotential e d := by
  constructor
  · intro h e he
    constructor
    · intro hp
      exact h e.arc.tail e.arc.head ⟨e, he, Or.inl ⟨rfl, rfl, hp⟩⟩
    · intro hp
      exact h e.arc.head e.arc.tail ⟨e, he, Or.inr ⟨rfl, rfl, hp⟩⟩
  · intro h u v hs
    obtain ⟨e, he, hforward | hreverse⟩ := hs
    · obtain ⟨rfl, rfl, hp⟩ := hforward
      exact (h e he).1 hp
    · obtain ⟨rfl, rfl, hp⟩ := hreverse
      exact (h e he).2 hp

/-- An accepted push along a tight move preserves both residual inequalities.
Any newly positive reverse orientation obeys the old labels by tightness. -/
theorem push_entry_preserves_potential (e result : Entry V) (backward : Bool)
    (delta : Nat) (d : V → Nat) (hp : EntryPotential e d)
    (ht : TightMove e backward d) (hpush : pushEntry e backward delta = some result) :
    EntryPotential result d := by
  cases backward <;> simp only [pushEntry, Bool.false_eq_true, ite_false, ite_true] at hpush
  · split at hpush
    · cases hpush
      unfold EntryPotential at *
      dsimp only at *
      simp only [TightMove, moveTail, moveHead, Bool.false_eq_true, ite_false] at ht
      constructor
      · intro hf
        apply hp.1
        omega
      · intro _
        omega
    · contradiction
  · split at hpush
    · cases hpush
      unfold EntryPotential at *
      dsimp only at *
      simp only [TightMove, moveTail, moveHead, ite_true] at ht
      constructor
      · intro _
        omega
      · intro hr
        apply hp.2
        omega
    · contradiction

/-- Potential preservation refers to the actual indexed update, retaining the
selected original record and its orientation rather than assuming an oracle. -/
theorem augment_at_preserves_potential (entries result : List (Entry V))
    (i : Nat) (backward : Bool) (delta : Nat) (e : Entry V) (d : V → Nat)
    (he : entries[i]? = some e) (hp : ResidualPotential entries d)
    (ht : TightMove e backward d)
    (hupdate : augmentAt entries i backward delta = some result) :
    ResidualPotential result d := by
  rw [residual_potential_iff_entries] at hp ⊢
  induction entries generalizing i result with
  | nil => simp at he
  | cons a entries ih =>
    cases i with
    | zero =>
      have hae : a = e := by simpa using he
      subst a
      cases hu : pushEntry e backward delta with
      | none => simp [augmentAt, hu] at hupdate
      | some e' =>
        simp only [augmentAt, hu, Option.map_some, Option.some.injEq] at hupdate
        subst result
        intro q hq
        rcases List.mem_cons.mp hq with hqe | hq
        · subst q
          exact push_entry_preserves_potential e e' backward delta d (hp e (by simp)) ht hu
        · exact hp q (by simp [hq])
    | succ i =>
      cases hu : augmentAt entries i backward delta with
      | none => simp [augmentAt, hu] at hupdate
      | some tail =>
        simp only [augmentAt, hu, Option.map_some, Option.some.injEq] at hupdate
        subst result
        have htail := ih tail i he (fun q hq => hp q (by simp [hq])) hu
        intro q hq
        rcases List.mem_cons.mp hq with hqa | hq
        · subst q
          exact hp a (by simp)
        · exact htail q hq

/-- A finite walk always contains a shortest witness; this uses well-ordering of
natural lengths, without a magnitude-dependent optimization assumption. -/
theorem residual_walk_has_shortest (entries : List (Entry V)) (s v : V) (k : Nat)
    (hwalk : ResidualWalk entries s k v) :
    ∃ l, l ≤ k ∧ ShortestResidualWalk entries s l v := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hsmall : ∃ l, l < k ∧ ResidualWalk entries s l v
    · obtain ⟨l, hl, hw⟩ := hsmall
      obtain ⟨r, hr, hs⟩ := ih l hl hw
      exact ⟨r, by omega, hs⟩
    · refine ⟨k, Nat.le_refl _, hwalk, ?_⟩
      intro l hl
      by_cases hlt : l < k
      · exact False.elim (hsmall ⟨l, hlt, hl⟩)
      · omega

/-- Executable layer saturation produces walks within its remaining layer budget. -/
theorem search_layers_walk_bound {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) (fuel depth : Nat) (U : Fin n → Bool)
    (hU : ∀ v, U v = true → ∃ k, k ≤ depth ∧ ResidualWalk entries s k v) :
    ∀ v, searchLayers (residualArcs entries) fuel U v = true →
      ∃ k, k ≤ depth + fuel ∧ ResidualWalk entries s k v := by
  induction fuel generalizing depth U with
  | zero => simpa only [searchLayers, Nat.add_zero] using hU
  | succ fuel ih =>
    simp only [searchLayers]
    split
    · intro v hv
      obtain ⟨k, hk, hw⟩ := hU v hv
      exact ⟨k, by omega, hw⟩
    · have hnext : ∀ v, expandReach (residualArcs entries) U v = true →
          ∃ k, k ≤ depth+1 ∧ ResidualWalk entries s k v := by
        intro v hv
        rcases (expand_reach_iff _ _ v).mp hv with hu | ⟨a, ha, ht, hp, hh⟩
        · obtain ⟨k, hk, hw⟩ := hU v hu
          exact ⟨k, by omega, hw⟩
        · obtain ⟨k, hk, hw⟩ := hU a.tail ht
          have hs : ResidualStep entries a.tail v :=
            (residual_step_iff_arc entries a.tail v).mpr ⟨a, ha, rfl, hh, hp⟩
          exact ⟨k+1, by omega, .step hw hs⟩
      intro v hv
      obtain ⟨k, hk, hw⟩ := ih (depth+1) _ hnext v hv
      exact ⟨k, by omega, hw⟩

/-- Every reachable vertex has a shortest residual walk of at most n edges. -/
theorem reachable_shortest_walk_bounded {n : Nat} (entries : List (Entry (Fin n)))
    (s v : Fin n) (hr : ResidualReach entries s v) :
    ∃ k, k ≤ n ∧ ShortestResidualWalk entries s k v := by
  have hs := (residual_search_correct entries s v).mpr hr
  have hU : ∀ w : Fin n, decide (w = s) = true →
      ∃ k, k ≤ 0 ∧ ResidualWalk entries s k w := by
    intro w hw
    have he : w = s := by simpa using hw
    subst w
    exact ⟨0, Nat.le_refl _, .zero⟩
  obtain ⟨k, hk, hw⟩ := search_layers_walk_bound entries s n 0 _ hU v hs
  obtain ⟨l, hl, hshort⟩ := residual_walk_has_shortest entries s v k hw
  exact ⟨l, by omega, hshort⟩

/-- Exact shortest labels along a prefix and its one-step extension differ by one. -/
theorem shortest_extension_tight (entries : List (Entry V)) (s u v : V)
    (k : Nat) (d : V → Nat) (hu : ShortestResidualWalk entries s (d u) u)
    (hv : ShortestResidualWalk entries s (d v) v)
    (hprefix : ResidualWalk entries s k u) (hstep : ResidualStep entries u v)
    (hshort : ShortestResidualWalk entries s (k+1) v) : d v = d u + 1 := by
  have hp := shortest_walk_prefix entries s u v k hprefix hstep hshort
  have hku := shortest_walk_length_unique entries s u k (d u) hp hu
  have hkv := shortest_walk_length_unique entries s v (k+1) (d v) hshort hv
  omega

/-- A path trace whose every actual update follows a tight old-distance move. -/
inductive TightAugmentTrace (d : V → Nat) (delta : Nat) :
    List (Entry V) → V → List (Entry V) → V → Prop
  | refl (entries : List (Entry V)) (v : V) : TightAugmentTrace d delta entries v entries v
  | step {entries middle result : List (Entry V)} {u v w : V}
      (i : Nat) (backward : Bool) (e : Entry V)
      (he : entries[i]? = some e)
      (ht : moveTail e backward = u) (hh : moveHead e backward = v)
      (hp : augmentAt entries i backward delta = some middle)
      (tight : d v = d u + 1)
      (rest : TightAugmentTrace d delta middle v result w) :
      TightAugmentTrace d delta entries u result w

theorem tight_trace_augmentation (d : V → Nat) (delta : Nat)
    (entries result : List (Entry V)) (u v : V)
    (h : TightAugmentTrace d delta entries u result v) :
    AugmentTrace delta entries u result v := by
  induction h with
  | refl => exact .refl _ _
  | step i backward e he ht hh hp _ _ ih => exact .step i backward e he ht hh hp ih

/-- An entire tight path preserves the original distance potential. -/
theorem tight_trace_preserves_potential (d : V → Nat) (delta : Nat)
    (entries result : List (Entry V)) (u v : V) (hd : ResidualPotential entries d)
    (h : TightAugmentTrace d delta entries u result v) : ResidualPotential result d := by
  induction h with
  | refl => exact hd
  | step i backward e he ht hh hp hlabel _ ih =>
    apply ih
    apply augment_at_preserves_potential _ _ i backward delta e d he hd
    · unfold TightMove
      rw [ht, hh]
      exact hlabel
    · exact hp

/-- No new walk after a tight augmentation can improve any old source-zero
potential label. When those labels are shortest distances, this is the
Edmonds--Karp distance-monotonicity conclusion. -/
theorem tight_augmentation_no_shorter_walk (d : V → Nat) (delta : Nat)
    (entries result : List (Entry V)) (s t v : V) (hd : ResidualPotential entries d)
    (hs : d s = 0) (h : TightAugmentTrace d delta entries s result t)
    (k : Nat) (hw : ResidualWalk result s k v) : d v ≤ k := by
  exact potential_le_walk_length result s v d
    (tight_trace_preserves_potential d delta entries result s t hd h) hs k hw

/-- Semantic shortest distance, with n+1 as the unreachable sentinel. The finite
walk theorem proves that every reachable distance is at most n. -/
noncomputable def shortestDistance {n : Nat} (entries : List (Entry (Fin n)))
    (s v : Fin n) : Nat := by
  classical
  exact if h : ResidualReach entries s v then
    Classical.choose (reachable_shortest_walk_bounded entries s v h)
  else n+1

theorem shortest_distance_reachable {n : Nat} (entries : List (Entry (Fin n)))
    (s v : Fin n) (h : ResidualReach entries s v) :
    shortestDistance entries s v ≤ n ∧
      ShortestResidualWalk entries s (shortestDistance entries s v) v := by
  unfold shortestDistance
  rw [dite_eq_left h]
  exact Classical.choose_spec (reachable_shortest_walk_bounded entries s v h)

theorem shortest_distance_unreachable {n : Nat} (entries : List (Entry (Fin n)))
    (s v : Fin n) (h : ¬ ResidualReach entries s v) : shortestDistance entries s v = n+1 := by
  simp [shortestDistance, h]

theorem shortest_distance_le_sentinel {n : Nat} (entries : List (Entry (Fin n)))
    (s v : Fin n) : shortestDistance entries s v ≤ n+1 := by
  classical
  by_cases h : ResidualReach entries s v
  · have hb := (shortest_distance_reachable entries s v h).1
    omega
  · rw [shortest_distance_unreachable entries s v h]
    exact Nat.le_refl _

theorem shortest_distance_source {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) : shortestDistance entries s s = 0 := by
  have h := (shortest_distance_reachable entries s s .source).2
  have hle := h.2 0 .zero
  omega

/-- Actual semantic shortest labels satisfy every residual triangle inequality,
including edges incident to unreachable vertices. -/
theorem shortest_distance_potential {n : Nat} (entries : List (Entry (Fin n)))
    (s : Fin n) : ResidualPotential entries (shortestDistance entries s) := by
  classical
  intro u v huv
  by_cases hu : ResidualReach entries s u
  · have hv : ResidualReach entries s v := .next hu huv
    have hdu := (shortest_distance_reachable entries s u hu).2
    have hdv := (shortest_distance_reachable entries s v hv).2
    exact hdv.2 _ (.step hdu.1 huv)
  · rw [shortest_distance_unreachable entries s u hu]
    have hv := shortest_distance_le_sentinel entries s v
    omega

/-- A tight actual augmentation makes every semantic shortest label nondecreasing.
The proof supplies the old distance-potential premise from the graph itself. -/
theorem shortest_distance_nondecreasing {n : Nat} (delta : Nat)
    (entries result : List (Entry (Fin n))) (s t v : Fin n)
    (h : TightAugmentTrace (shortestDistance entries s) delta entries s result t) :
    shortestDistance entries s v ≤ shortestDistance result s v := by
  classical
  by_cases hv : ResidualReach result s v
  · have hw := (shortest_distance_reachable result s v hv).2.1
    exact tight_augmentation_no_shorter_walk (shortestDistance entries s) delta
      entries result s t v (shortest_distance_potential entries s)
      (shortest_distance_source entries s) h _ hw
  · rw [shortest_distance_unreachable result s v hv]
    exact shortest_distance_le_sentinel entries s v

/-- No previously unreachable vertex becomes reachable during a tight augmentation. -/
theorem tight_augmentation_preserves_unreachability {n : Nat} (delta : Nat)
    (entries result : List (Entry (Fin n))) (s t v : Fin n)
    (h : TightAugmentTrace (shortestDistance entries s) delta entries s result t)
    (hv : ¬ ResidualReach entries s v) : ¬ ResidualReach result s v := by
  intro hnew
  have hmono := shortest_distance_nondecreasing delta entries result s t v h
  have hbound := (shortest_distance_reachable result s v hnew).1
  rw [shortest_distance_unreachable entries s v hv] at hmono
  omega

end Flow
end Paper2
