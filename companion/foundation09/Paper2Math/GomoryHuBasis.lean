import Paper2Math.GomoryHuBasics

/-! A cut-tree is represented by its actual endpoint edges and fundamental
shores. The two-point cut expansion avoids any assumed path/coverage theorem.
It is preserved directly by the recursive tree merge. -/
noncomputable section
namespace Paper2Math.GomoryHu
open Paper2 Paper2.GR

structure TreeEdge (n : Nat) where
  left : Fin n
  right : Fin n
  shore : Shore n

structure TreeData (n : Nat) where
  projection : Fin n → Fin n
  edges : List (TreeEdge n)
  calls : Nat

def expansion {n : Nat} (es : List (TreeEdge n)) (U : Shore n) (u v : Fin n) : Bool :=
  xorFold (es.map (fun e => xor (U e.left) (U e.right) && xor (e.shore u) (e.shore v)))

structure BasisSpec {n : Nat} (R : List (Fin n)) (D : TreeData n) : Prop where
  project_mem : ∀ v, D.projection v ∈ R
  project_fixed : ∀ v ∈ R, D.projection v = v
  endpoints : ∀ e ∈ D.edges, e.left ∈ R ∧ e.right ∈ R
  expand : ∀ U u v, xor (U (D.projection u)) (U (D.projection v)) = expansion D.edges U u v

def MinimumEdges {n : Nat} (es : Graph n) (D : TreeData n) : Prop :=
  ∀ e ∈ D.edges, MinimumCut (cutValue es) e.left e.right e.shore

theorem xor_true_iff_ne (a b : Bool) : xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem basis_separating_edge {n : Nat} {R : List (Fin n)} {D : TreeData n}
    (hD : BasisSpec R D) (U : Shore n) (u v : Fin n)
    (hsep : U (D.projection u) ≠ U (D.projection v)) :
    ∃ e ∈ D.edges, U e.left ≠ U e.right ∧ e.shore u ≠ e.shore v := by
  have hh : expansion D.edges U u v = true := by
    rw [← hD.expand]
    exact (xor_true_iff_ne _ _).mpr hsep
  obtain ⟨e, he, hc⟩ := xor_fold_true_exists D.edges _ hh
  have hc' := Bool.and_eq_true_iff.mp hc
  exact ⟨e, he, (xor_true_iff_ne _ _).mp hc'.1, (xor_true_iff_ne _ _).mp hc'.2⟩

def singleData {n : Nat} (r : Fin n) : TreeData n := ⟨fun _ => r, [], 0⟩

theorem single_basis {n : Nat} (r : Fin n) : BasisSpec [r] (singleData r) := by
  constructor
  · intro v; simp [singleData]
  · intro v hv
    simp only [List.mem_singleton] at hv
    subst v
    rfl
  · intro e he; simp [singleData] at he
  · intro U u v; simp [singleData, expansion, xorFold]

theorem single_minimum_edges {n : Nat} (es : Graph n) (r : Fin n) :
    MinimumEdges es (singleData r) := by
  intro e he
  simp [singleData] at he

/-- Pull a cut back from a contracted graph; the terminal endpoints are retained. -/
def pullEntry {n : Nat} (W : Shore n) (anchor : Fin n) (e : TreeEdge n) : TreeEdge n :=
  ⟨e.left, e.right, pullShore W anchor e.shore⟩

def bridgeEntry {n : Nat} (W : Shore n) (s t : Fin n) (D₁ D₂ : TreeData n) : TreeEdge n :=
  ⟨D₁.projection t, D₂.projection s, W⟩

def mergeData {n : Nat} (W : Shore n) (s t : Fin n) (D₁ D₂ : TreeData n) : TreeData n :=
  ⟨fun v => if W v then D₁.projection v else D₂.projection v,
    D₁.edges.map (pullEntry W t) ++
      (D₂.edges.map (pullEntry (complement W) s) ++ [bridgeEntry W s t D₁ D₂]),
    1 + D₁.calls + D₂.calls⟩

theorem expansion_append {n : Nat} (as bs : List (TreeEdge n)) (U : Shore n) (u v : Fin n) :
    expansion (as ++ bs) U u v = xor (expansion as U u v) (expansion bs U u v) := by
  simp only [expansion, List.map_append, xor_fold_append]

theorem expansion_pull {n : Nat} (es : List (TreeEdge n))
    (W : Shore n) (anchor : Fin n) (U : Shore n) (u v : Fin n) :
    expansion (es.map (pullEntry W anchor)) U u v =
      expansion es U (collapse W anchor u) (collapse W anchor v) := by
  simp only [expansion, List.map_map]
  rfl

theorem merge_expansion {n : Nat} (W : Shore n) (s t : Fin n)
    (D₁ D₂ : TreeData n) (U : Shore n) (u v : Fin n) :
    expansion (mergeData W s t D₁ D₂).edges U u v =
      xor (expansion D₁.edges U (collapse W t u) (collapse W t v))
        (xor (expansion D₂.edges U (collapse (complement W) s u) (collapse (complement W) s v))
          (xor (U (D₁.projection t)) (U (D₂.projection s)) && xor (W u) (W v))) := by
  change expansion (D₁.edges.map (pullEntry W t) ++
    (D₂.edges.map (pullEntry (complement W) s) ++ [bridgeEntry W s t D₁ D₂])) U u v = _
  rw [expansion_append, expansion_append, expansion_pull, expansion_pull]
  simp only [expansion, List.map_cons, List.map_nil, xorFold, bridgeEntry, Bool.xor_false]

private theorem xor_bridge (a b c d : Bool) :
    xor (xor a b) (xor (xor c d) (xor b c)) = xor a d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_bridge_reverse (a b c d : Bool) :
    xor (xor a b) (xor (xor c d) (xor a d)) = xor c b := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The concrete merge preserves the complete Boolean cut expansion. -/
theorem merge_basis {n : Nat} (R : List (Fin n)) (W : Shore n) (s t : Fin n)
    (D₁ D₂ : TreeData n) (h₁ : BasisSpec (R.filter W) D₁)
    (h₂ : BasisSpec (R.filter (complement W)) D₂) :
    BasisSpec R (mergeData W s t D₁ D₂) := by
  constructor
  · intro v
    cases hv : W v
    · simpa [mergeData, hv] using (List.mem_filter.mp (h₂.project_mem v)).1
    · simpa [mergeData, hv] using (List.mem_filter.mp (h₁.project_mem v)).1
  · intro v hv
    cases hw : W v
    · have hm : v ∈ R.filter (complement W) := by simp [hv, complement, hw]
      simpa [mergeData, hw] using h₂.project_fixed v hm
    · have hm : v ∈ R.filter W := by simp [hv, hw]
      simpa [mergeData, hw] using h₁.project_fixed v hm
  · intro e he
    simp only [mergeData, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | rfl
    · exact ⟨(List.mem_filter.mp (h₁.endpoints x hx).1).1,
        (List.mem_filter.mp (h₁.endpoints x hx).2).1⟩
    · exact ⟨(List.mem_filter.mp (h₂.endpoints x hx).1).1,
        (List.mem_filter.mp (h₂.endpoints x hx).2).1⟩
    · exact ⟨(List.mem_filter.mp (h₁.project_mem t)).1,
        (List.mem_filter.mp (h₂.project_mem s)).1⟩
  · intro U u v
    rw [merge_expansion, ← h₁.expand, ← h₂.expand]
    cases hu : W u <;> cases hv : W v
    · simp [mergeData, collapse, complement, hu, hv]
    · simpa [mergeData, collapse, complement, hu, hv]
        using (xor_bridge_reverse (U (D₁.projection t)) (U (D₁.projection v))
          (U (D₂.projection u)) (U (D₂.projection s))).symm
    · simpa [mergeData, collapse, complement, hu, hv]
        using (xor_bridge (U (D₁.projection u)) (U (D₁.projection t))
          (U (D₂.projection s)) (U (D₂.projection v))).symm
    · simp [mergeData, collapse, complement, hu, hv]

/-- Left recursive minimum cuts lift without additional oracle calls. -/
theorem merge_left_minimum {n : Nat} (es : Graph n) (R : List (Fin n))
    {s t : Fin n} {W : Shore n} (hW : MinimumCut (cutValue es) s t W)
    {D₁ : TreeData n} (h₁ : BasisSpec (R.filter W) D₁)
    (hm₁ : MinimumEdges (contractGraph es W t) D₁) (e : TreeEdge n) (he : e ∈ D₁.edges) :
    MinimumCut (cutValue es) e.left e.right (pullEntry W t e).shore := by
  exact contraction_minimum_lifts es hW
    (List.mem_filter.mp (h₁.endpoints e he).1).2
    (List.mem_filter.mp (h₁.endpoints e he).2).2 e.shore (hm₁ e he)

theorem merge_right_minimum {n : Nat} (es : Graph n) (R : List (Fin n))
    {s t : Fin n} {W : Shore n} (hW : MinimumCut (cutValue es) s t W)
    {D₂ : TreeData n} (h₂ : BasisSpec (R.filter (complement W)) D₂)
    (hm₂ : MinimumEdges (contractGraph es (complement W) s) D₂)
    (e : TreeEdge n) (he : e ∈ D₂.edges) :
    MinimumCut (cutValue es) e.left e.right (pullEntry (complement W) s e).shore := by
  exact contraction_minimum_lifts es (minimum_cut_complement (cut_value_symmetric es) hW)
    (List.mem_filter.mp (h₂.endpoints e he).1).2
    (List.mem_filter.mp (h₂.endpoints e he).2).2 e.shore (hm₂ e he)

/-- The attachment representatives may differ from the queried source and sink.
The cut expansion proves that the connecting edge is still a true minimum. -/
theorem merge_bridge_minimum {n : Nat} (es : Graph n) (R : List (Fin n))
    {s t : Fin n} {W : Shore n} (hs : s ∈ R) (ht : t ∈ R)
    (hW : MinimumCut (cutValue es) s t W)
    {D₁ D₂ : TreeData n} (h₁ : BasisSpec (R.filter W) D₁)
    (h₂ : BasisSpec (R.filter (complement W)) D₂)
    (hm₁ : MinimumEdges (contractGraph es W t) D₁)
    (hm₂ : MinimumEdges (contractGraph es (complement W) s) D₂) :
    MinimumCut (cutValue es) (D₁.projection t) (D₂.projection s) W := by
  refine ⟨(List.mem_filter.mp (h₁.project_mem t)).2, ?_, ?_⟩
  · have hh := (List.mem_filter.mp (h₂.project_mem s)).2
    simpa [complement] using hh
  · intro X hXa hXb
    by_cases hst : X s ≠ X t
    · exact minimum_cut_compare_separating (cut_value_symmetric es) hW X hst
    · have heq : X s = X t := not_not.mp hst
      cases hxs : X s with
      | false =>
        have hsfix := h₁.project_fixed s (by simp [hs, hW.1])
        have hsep : X (D₁.projection t) ≠ X (D₁.projection s) := by
          rw [hsfix, hXa, hxs]
          decide
        obtain ⟨e, he, heX, heS⟩ := basis_separating_edge h₁ X t s hsep
        have hm := merge_left_minimum es R hW h₁ hm₁ e he
        have hsep' : (pullEntry W t e).shore s ≠ (pullEntry W t e).shore t := by
          simpa [pullEntry, pullShore, collapse, hW.1, hW.2.1] using heS.symm
        exact le_trans (minimum_cut_compare_separating (cut_value_symmetric es) hW _ hsep')
          (minimum_cut_compare_separating (cut_value_symmetric es) hm X heX)
      | true =>
        have htfix := h₂.project_fixed t (by simp [ht, complement, hW.2.1])
        have hxt : X t = true := heq.symm.trans hxs
        have hsep : X (D₂.projection s) ≠ X (D₂.projection t) := by
          rw [htfix, hXb, hxt]
          decide
        obtain ⟨e, he, heX, heS⟩ := basis_separating_edge h₂ X s t hsep
        have hm := merge_right_minimum es R hW h₂ hm₂ e he
        have hsep' : (pullEntry (complement W) s e).shore s ≠
            (pullEntry (complement W) s e).shore t := by
          simpa [pullEntry, pullShore, collapse, complement, hW.1, hW.2.1] using heS
        exact le_trans (minimum_cut_compare_separating (cut_value_symmetric es) hW _ hsep')
          (minimum_cut_compare_separating (cut_value_symmetric es) hm X heX)

theorem merge_minimum_edges {n : Nat} (es : Graph n) (R : List (Fin n))
    {s t : Fin n} {W : Shore n} (hs : s ∈ R) (ht : t ∈ R)
    (hW : MinimumCut (cutValue es) s t W)
    {D₁ D₂ : TreeData n} (h₁ : BasisSpec (R.filter W) D₁)
    (h₂ : BasisSpec (R.filter (complement W)) D₂)
    (hm₁ : MinimumEdges (contractGraph es W t) D₁)
    (hm₂ : MinimumEdges (contractGraph es (complement W) s) D₂) :
    MinimumEdges es (mergeData W s t D₁ D₂) := by
  intro e he
  simp only [mergeData, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl
  · exact merge_left_minimum es R hW h₁ hm₁ e he
  · exact merge_right_minimum es R hW h₂ hm₂ e he
  · exact merge_bridge_minimum es R hs ht hW h₁ h₂ hm₁ hm₂

end Paper2Math.GomoryHu
