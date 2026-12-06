import Paper2.ResidualNetwork

/-!
A finite executable reachability search on the explicit residual network.
Each round adds the heads of all positive arcs whose tails have been reached.
The proof uses strict growth of the reached set, so at most n rounds suffice.
This is a correctness reference for breadth-first layers. It is not the queue
implementation or the O(N+E) search accounting required by Edmonds--Karp.
-/

namespace Paper2
namespace Flow

def arcStep (arcs : List (Arc V)) (u v : V) : Prop :=
  ∃ a ∈ arcs, a.tail = u ∧ a.head = v ∧ 0 < a.capacity

def expandReach [DecidableEq V] (arcs : List (Arc V)) (U : V → Bool) (v : V) : Bool :=
  U v || arcs.any (fun a => U a.tail && decide (0 < a.capacity) && decide (a.head = v))

def closedCheck (arcs : List (Arc V)) (U : V → Bool) : Bool :=
  arcs.all fun a => !U a.tail || decide (a.capacity = 0) || U a.head

def ArcClosed (arcs : List (Arc V)) (U : V → Bool) : Prop :=
  ∀ a ∈ arcs, U a.tail = true → 0 < a.capacity → U a.head = true

@[simp] theorem closed_check_iff (arcs : List (Arc V)) (U : V → Bool) :
    closedCheck arcs U = true ↔ ArcClosed arcs U := by
  simp only [closedCheck, List.all_eq_true]
  constructor
  · intro h a ha ht hp
    have := h a ha
    simp [ht, Nat.ne_of_gt hp] at this
    exact this
  · intro h a ha
    cases ht : U a.tail with
    | false => simp
    | true =>
      by_cases hp : 0 < a.capacity
      · simp [h a ha ht hp]
      · have hz : a.capacity = 0 := by omega
        simp [hz]

@[simp] theorem expand_reach_iff [DecidableEq V] (arcs : List (Arc V))
    (U : V → Bool) (v : V) :
    expandReach arcs U v = true ↔
      U v = true ∨ ∃ a ∈ arcs, U a.tail = true ∧ 0 < a.capacity ∧ a.head = v := by
  simp only [expandReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨a, ha, ⟨hu, hp⟩, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, hu, hp, hv⟩
  · rintro (h | ⟨a, ha, hu, hp, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, ⟨hu, hp⟩, hv⟩

theorem expand_extends [DecidableEq V] (arcs : List (Arc V)) (U : V → Bool)
    (v : V) (hv : U v = true) : expandReach arcs U v = true :=
  (expand_reach_iff arcs U v).mpr (Or.inl hv)

private theorem filter_length_mono (xs : List V) (U W : V → Bool)
    (h : ∀ v, U v = true → W v = true) : (xs.filter U).length ≤ (xs.filter W).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x
    cases hu : U x <;> cases hw : W x <;> simp [hu, hw] at * <;> omega

private theorem filter_length_strict (xs : List V) (U W : V → Bool)
    (h : ∀ v, U v = true → W v = true)
    (v : V) (hv : v ∈ xs) (hu : U v = false) (hw : W v = true) :
    (xs.filter U).length < (xs.filter W).length := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with heq | htail
    · subst v
      have ht := filter_length_mono xs U W h
      simp [hu, hw]
      omega
    · have ht := ih htail
      have hx := h x
      cases hux : U x <;> cases hwx : W x <;> simp [hux, hwx] at * <;> omega

def reachedCount {n : Nat} (U : Fin n → Bool) : Nat :=
  ((List.finRange n).filter U).length

theorem reached_count_le {n : Nat} (U : Fin n → Bool) : reachedCount U ≤ n := by
  have h := List.length_filter_le U (List.finRange n)
  simpa [reachedCount] using h

theorem full_count_closed {n : Nat} (arcs : List (Arc (Fin n))) (U : Fin n → Bool)
    (hfull : n ≤ reachedCount U) : ArcClosed arcs U := by
  have hle := reached_count_le U
  have heq : ((List.finRange n).filter U).length = (List.finRange n).length := by
    simp only [List.length_finRange]; unfold reachedCount at hfull hle; omega
  have hall := List.length_filter_eq_length_iff.mp heq
  intro a _ _ _
  exact hall a.head (by simp)

theorem not_closed_grows {n : Nat} (arcs : List (Arc (Fin n))) (U : Fin n → Bool)
    (hnot : closedCheck arcs U = false) : reachedCount U < reachedCount (expandReach arcs U) := by
  have hex : ∃ a ∈ arcs, U a.tail = true ∧ 0 < a.capacity ∧ U a.head = false := by
    have hn : ¬ ∀ a ∈ arcs, U a.tail = true → 0 < a.capacity → U a.head = true := by
      intro h
      have := (closed_check_iff arcs U).mpr h
      simp [hnot] at this
    by_cases h : ∃ a ∈ arcs, U a.tail = true ∧ 0 < a.capacity ∧ U a.head = false
    · exact h
    · apply False.elim
      apply hn
      intro a ha ht hp
      cases hh : U a.head with
      | true => rfl
      | false => exact False.elim (h ⟨a, ha, ht, hp, hh⟩)
  obtain ⟨a, ha, ht, hp, hh⟩ := hex
  apply filter_length_strict _ U (expandReach arcs U) (expand_extends arcs U) a.head (by simp) hh
  exact (expand_reach_iff arcs U a.head).mpr (Or.inr ⟨a, ha, ht, hp, rfl⟩)

/-- A bounded breadth-first-layer saturation, stopping as soon as closed. -/
def searchLayers {n : Nat} (arcs : List (Arc (Fin n))) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, U => U
  | fuel + 1, U => if closedCheck arcs U then U else searchLayers arcs fuel (expandReach arcs U)

theorem search_layers_extends {n : Nat} (arcs : List (Arc (Fin n))) (fuel : Nat)
    (U : Fin n → Bool) (v : Fin n) (hv : U v = true) :
    searchLayers arcs fuel U v = true := by
  induction fuel generalizing U with
  | zero => exact hv
  | succ fuel ih =>
    simp only [searchLayers]
    split
    · exact hv
    · exact ih _ (expand_extends arcs U v hv)

/-- With sufficient remaining vertex budget, the search always reaches closure. -/
theorem search_layers_closed {n : Nat} (arcs : List (Arc (Fin n))) (fuel : Nat)
    (U : Fin n → Bool) (hbudget : n ≤ reachedCount U + fuel) :
    ArcClosed arcs (searchLayers arcs fuel U) := by
  induction fuel generalizing U with
  | zero => exact full_count_closed arcs U (by omega)
  | succ fuel ih =>
    simp only [searchLayers]
    cases hc : closedCheck arcs U with
    | true => simp only [ite_true]; exact (closed_check_iff arcs U).mp hc
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply ih
      have hg := not_closed_grows arcs U hc
      omega

/-- Searching residual arcs never introduces a nonreachable vertex. -/
theorem search_layers_sound {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n)
    (fuel : Nat) (U : Fin n → Bool)
    (hsound : ∀ v, U v = true → ResidualReach entries s v) :
    ∀ v, searchLayers (residualArcs entries) fuel U v = true → ResidualReach entries s v := by
  induction fuel generalizing U with
  | zero => exact hsound
  | succ fuel ih =>
    simp only [searchLayers]
    split
    · exact hsound
    · apply ih
      intro v hv
      rcases (expand_reach_iff _ _ v).mp hv with hold | ⟨a, ha, ht, hp, hh⟩
      · exact hsound v hold
      · exact .next (hsound a.tail ht)
          ((residual_step_iff_arc entries a.tail v).mpr ⟨a, ha, rfl, hh, hp⟩)

/-- Executable exact residual source-reachability predicate. -/
def residualSearch {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n) : Fin n → Bool :=
  searchLayers (residualArcs entries) n (fun v => decide (v = s))

theorem residual_search_correct {n : Nat} (entries : List (Entry (Fin n))) (s v : Fin n) :
    residualSearch entries s v = true ↔ ResidualReach entries s v := by
  constructor
  · apply search_layers_sound
    intro w hw
    have h : w = s := by simpa using hw
    subst w; exact .source
  · intro hr
    have hs : residualSearch entries s s = true := by
      apply search_layers_extends
      simp
    have hclosed : ArcClosed (residualArcs entries) (residualSearch entries s) :=
      search_layers_closed _ n _ (by omega)
    apply residual_reach_inside entries s (residualSearch entries s) hs _ v hr
    intro u w hu hstep
    obtain ⟨a, ha, ht, hh, hp⟩ := (residual_step_iff_arc entries u w).mp hstep
    have hu' : residualSearch entries s a.tail = true := ht ▸ hu
    have := hclosed a ha hu' hp
    exact hh ▸ this

/-- The executable search is extensionally the semantic reachable shore. -/
theorem residual_search_eq_reachable {n : Nat} (entries : List (Entry (Fin n))) (s : Fin n) :
    residualSearch entries s = reachableShore entries s := by
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [residual_search_correct, reachable_shore_true_iff]

/-- Exact least-minimum-cut recovery from a conserved terminal flow. -/
theorem residual_search_least_minimum {n : Nat} (entries : List (Entry (Fin n)))
    (s t : Fin n) (hc : Conserved entries s t) (hno : residualSearch entries s t = false) :
    LeastMinimumSourceCut (network entries) s t (residualSearch entries s) := by
  rw [residual_search_eq_reachable]
  apply reachable_cut_least_minimum entries s t hc
  intro hr
  have := (residual_search_correct entries s t).mpr hr
  simp [hno] at this

end Flow
end Paper2
