import Paper2Math.LRTWholeClassMaterialization

/-! First-encounter ties in the counted whole-class separator. A generated
fundamental shore inherits the index of its entry in the emitted cut tree. -/
noncomputable section
namespace Paper2Math.LRT
open Paper2
/-- A selected raw input position has a strictly better score than every
earlier valid candidate and a weakly better score than every later one. -/
def FirstScanMinimum {ι α : Type} (items : List ι) (candidate : ι → Option α)
    (score : α → Int) (a : α) : Prop :=
  ∃ front i rest, items = front ++ i :: rest ∧ candidate i = some a ∧
    (∀ j ∈ front, ∀ b, candidate j = some b → score a < score b) ∧
    (∀ j ∈ rest, ∀ b, candidate j = some b → score a ≤ score b)

private theorem integer_argmin_split {α : Type} (score : α → Int) (xs : List α) (a : α)
    (h : GR.integerArgmin score xs = some a) :
    ∃ front rest, xs = front ++ a :: rest ∧ (∀ b ∈ front, score a < score b) ∧
      (∀ b ∈ rest, score a ≤ score b) := by
  induction xs generalizing a with
  | nil => simp [GR.integerArgmin] at h
  | cons x xs ih =>
    cases hy : GR.integerArgmin score xs with
    | none =>
      have hn := (GR.integer_argmin_none_iff _ _).mp hy
      subst xs
      have hxa : x = a := Option.some.inj (by simpa [GR.integerArgmin] using h)
      subst a
      exact ⟨[],[],by simp⟩
    | some y =>
      by_cases hxy : score x ≤ score y
      · have hxa : x = a := Option.some.inj (by simpa [GR.integerArgmin,hy,hxy] using h)
        subst a
        refine ⟨[],xs,rfl,by simp,?_⟩
        intro b hb
        exact Int.le_trans hxy (GR.integer_argmin_le _ _ y hy b hb)
      · have hya : y = a := Option.some.inj (by simpa [GR.integerArgmin,hy,hxy] using h)
        subst a
        obtain ⟨front,rest,he,hf,hr⟩ := ih y hy
        refine ⟨x :: front,rest,by simp [he],?_,hr⟩
        intro b hb
        rcases List.mem_cons.mp hb with h | h
        · subst b
          omega
        · exact hf b h

theorem first_scan_minimum_of_argmin {ι α : Type} (items : List ι) (candidate : ι → Option α)
    (score : α → Int) (a : α) (h : GR.integerArgmin score (items.filterMap candidate) = some a) :
    FirstScanMinimum items candidate score a := by
  obtain ⟨front,rest,he,hf,hr⟩ := integer_argmin_split score _ a h
  obtain ⟨left,right,hitems,hl,hright⟩ := List.filterMap_eq_append_iff.mp he
  obtain ⟨skipped,i,tail,hi,hs,hc,ht⟩ := List.filterMap_eq_cons_iff.mp hright
  refine ⟨left ++ skipped,i,tail,by rw [hitems,hi,List.append_assoc],hc,?_,?_⟩
  · intro j hj b hb
    rcases List.mem_append.mp hj with hj | hj
    · apply hf b
      rw [← hl]
      exact List.mem_filterMap.mpr ⟨j,hj,hb⟩
    · rw [hs j hj] at hb
      cases hb
  · intro j hj b hb
    apply hr b
    rw [← ht]
    exact List.mem_filterMap.mpr ⟨j,hj,hb⟩

/-- The fixed input order of the reduced fee scan, including ineligible records. -/
def eligibleCandidate {V E : Type} (D : ReducedInstance V E)
    (U : V → Bool) : E → Option E :=
  Option.guard (fun d => D.allowed d && crossing D U d)

theorem local_charged_first_flip {n : Nat} {E : Type} [Fintype E]
    (D : ReducedInstance (Fin n) E) (U : GomoryHu.ChargedShore n)
    (hp : linearParity D.terminal (fun v => (U v).1) = 0) (F : Finset E)
    (h : (RAM.localSolveCharged D U).1 = some F) :
    ∃ e, F = {e} ∧ FirstScanMinimum D.order.items
      (eligibleCandidate D (fun v => (U v).1)) (fun d => (D.fee d : Int)) e := by
  rw [RAM.local_solve_charged_value] at h
  simp [localSolve,hp] at h
  obtain ⟨e,he,hF⟩ := h
  refine ⟨e,hF.symm,first_scan_minimum_of_argmin _ _ _ e ?_⟩
  simpa only [eligibleCandidate,List.filterMap_eq_filter,eligible] using he

def basisCandidate {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (D : ReducedInstance V E) (B : CutBasis V I) (i : I) : Option ((V → Bool) × Finset E) :=
  (localSolve D (B.shore i)).map (fun F => (B.shore i,F))

theorem full_reduced_charged_first_basis {n : Nat} {E : Type} [Fintype E]
    (root : Fin n) (D : ReducedInstance (Fin n) E) (p : Shore n × Finset E)
    (hp : (RAM.fullReducedCharged root D).1 = some p) :
    let T := GomoryHu.fullTreeCharged root (baseEdges D)
    let B := RAM.basisOfTree root T.value (RAM.full_charged_tree_basis root (baseEdges D))
    FirstScanMinimum (List.finRange T.value.edges.length) (basisCandidate D B)
      (fun a => (blossomCost D a.1 a.2 : Int)) p := by
  unfold RAM.fullReducedCharged at hp
  dsimp only at hp
  rw [RAM.solve_blossom_charged_value D _ _ _ (RAM.tree_query_charged_value root _ _)] at hp
  exact first_scan_minimum_of_argmin _ _ _ p hp

end Paper2Math.LRT

namespace Paper2Math.LRTWholeClass.RAM
open Paper2 Paper2Math.LRT Paper2Math.LRT.RAM Paper2Math.BlossomGraphCost

theorem augmented_support_position {n : Nat} (G : CompactInstance n)
    (i : Fin G.support.length) : (edgeIndex G (.inl i)).val = i.val := rfl

theorem augmented_spoke_position {n : Nat} (G : CompactInstance n)
    (v : Fin n) : (edgeIndex G (.inr v)).val = G.support.length + v.val := rfl

theorem augmented_vertex_positions {n : Nat} (v : Fin n) :
    (vertexEquiv n (some v)).val = v.val ∧ (vertexEquiv n none).val = n := by
  simp [vertexEquiv]

/-- On the packed public entry point, the raw reduced winner is selected in
increasing tree-edge index. The returned coordinates are its actual parity
reconstruction and packing on this very input and query. -/
theorem packed_first_basis {n : Nat} (G : CompactInstance n) (p : StoredParameter)
    (w : PackedPair G) (hw : (solveCounted G p).value = some w) :
    let cached := (cacheInputs G).1
    let index := edgeIndex G
    let D := (originalTableCharged G cached p.numerator p.denominator).1.toInstance index
    let R := (normalizeTableCharged D index).1.toInstance index D.order
    let root := vertexEquiv n none
    let T := GomoryHu.fullTreeCharged root (baseEdges R)
    let B := basisOfTree root T.value (full_charged_tree_basis root (baseEdges R))
    ∃ raw : Shore (n+1) × Finset (Edge G),
      FirstScanMinimum (List.finRange T.value.edges.length) (basisCandidate R B)
        (fun a => (blossomCost R a.1 a.2 : Int)) raw ∧
      R.order.index = index ∧
      w = (packOutputCharged G cached p.numerator p.denominator raw.1
        (switchFlips D raw.1 raw.2)).1 := by
  dsimp only
  let cached := (cacheInputs G).1
  let index := edgeIndex G
  let D := (originalTableCharged G cached p.numerator p.denominator).1.toInstance index
  let R := (normalizeTableCharged D index).1.toInstance index D.order
  let root := vertexEquiv n none
  cases hr : (fullReducedCharged root R).1 with
  | none =>
    have ha : (fullOriginalCharged root D index).1 = none := by
      unfold fullOriginalCharged
      dsimp only
      rw [hr]
    unfold solveCounted at hw
    dsimp only at hw
    rw [ha] at hw
    cases hw
  | some raw =>
    have ha : (fullOriginalCharged root D index).1 =
        some (raw.1,switchFlips D raw.1 raw.2) := by
      unfold fullOriginalCharged
      dsimp only
      rw [hr]
      simp [switch_flips_charged_value]
    refine ⟨raw,full_reduced_charged_first_basis root R raw hr,rfl,?_⟩
    unfold solveCounted at hw
    dsimp only at hw
    rw [ha] at hw
    exact (Option.some.inj hw).symm

end Paper2Math.LRTWholeClass.RAM
