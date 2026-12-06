import Paper2Math.GomoryHuBasis

/-! Actual finite-fuel Gomory--Hu divide-and-conquer execution. One ordinary
minimum cut is issued per split of the remaining terminal list. The proof
simultaneously establishes exact fundamental cuts and exactly |R|-1 calls. -/
noncomputable section
namespace Paper2Math.GomoryHu
open Paper2 Paper2.GR

def buildTree (engine : Paper2.LeastCutEngine) {n : Nat} (fallback : Fin n)
    (es : Graph n) (R : List (Fin n)) : Nat → TreeData n
  | 0 => singleData fallback
  | fuel + 1 =>
    match R with
    | [] => singleData fallback
    | [r] => singleData r
    | s :: t :: rs =>
      let W := ordinaryCut engine es s t
      let D₁ := buildTree engine s (contractGraph es W t) ((s :: t :: rs).filter W) fuel
      let D₂ := buildTree engine t (contractGraph es (complement W) s)
        ((s :: t :: rs).filter (complement W)) fuel
      mergeData W s t D₁ D₂

theorem filter_complement_length {n : Nat} (R : List (Fin n)) (W : Shore n) :
    (R.filter W).length + (R.filter (complement W)).length = R.length := by
  induction R with
  | nil => simp
  | cons v vs ih => cases hv : W v <;> simp [complement, hv] at * <;> omega

theorem build_tree_certificate (engine : Paper2.LeastCutEngine) {n : Nat}
    (fallback : Fin n) (es : Graph n) (R : List (Fin n)) (fuel : Nat)
    (hnodup : R.Nodup) (hne : R ≠ []) (hfuel : R.length ≤ fuel) :
    BasisSpec R (buildTree engine fallback es R fuel) ∧
    MinimumEdges es (buildTree engine fallback es R fuel) ∧
    (buildTree engine fallback es R fuel).calls + 1 = R.length ∧
    (buildTree engine fallback es R fuel).edges.length + 1 = R.length := by
  induction fuel generalizing fallback es R with
  | zero =>
    have hr : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact False.elim (hne hr)
  | succ fuel ih =>
    cases R with
    | nil => exact False.elim (hne rfl)
    | cons s R =>
      cases R with
      | nil =>
        exact ⟨single_basis s, single_minimum_edges es s, rfl, rfl⟩
      | cons t rs =>
        have hst : s ≠ t := by
          intro he
          exact (List.nodup_cons.mp hnodup).1 (by simp [he])
        let W := ordinaryCut engine es s t
        have hW : MinimumCut (cutValue es) s t W := ordinary_cut_correct engine es s t hst
        let R₁ := (s :: t :: rs).filter W
        let R₂ := (s :: t :: rs).filter (complement W)
        have hs : s ∈ R₁ := by simp [R₁, hW.1]
        have ht : t ∈ R₂ := by simp [R₂, complement, hW.2.1]
        have hn₁ : R₁ ≠ [] := by intro he; simp [he] at hs
        have hn₂ : R₂ ≠ [] := by intro he; simp [he] at ht
        have hp₁ : 0 < R₁.length := List.length_pos_iff.mpr hn₁
        have hp₂ : 0 < R₂.length := List.length_pos_iff.mpr hn₂
        have hsum : R₁.length + R₂.length = (s :: t :: rs).length :=
          filter_complement_length _ W
        have hf₁ : R₁.length ≤ fuel := by omega
        have hf₂ : R₂.length ≤ fuel := by omega
        have hd₁ : R₁.Nodup := hnodup.filter W
        have hd₂ : R₂.Nodup := hnodup.filter (complement W)
        obtain ⟨hb₁, hm₁, hc₁, he₁⟩ := ih s (contractGraph es W t) R₁ hd₁ hn₁ hf₁
        obtain ⟨hb₂, hm₂, hc₂, he₂⟩ := ih t (contractGraph es (complement W) s) R₂ hd₂ hn₂ hf₂
        let D₁ := buildTree engine s (contractGraph es W t) R₁ fuel
        let D₂ := buildTree engine t (contractGraph es (complement W) s) R₂ fuel
        change BasisSpec (s :: t :: rs) (mergeData W s t D₁ D₂) ∧
          MinimumEdges es (mergeData W s t D₁ D₂) ∧
          (mergeData W s t D₁ D₂).calls + 1 = (s :: t :: rs).length ∧
          (mergeData W s t D₁ D₂).edges.length + 1 = (s :: t :: rs).length
        refine ⟨merge_basis _ W s t D₁ D₂ hb₁ hb₂,
          merge_minimum_edges es _ (by simp) (by simp) hW hb₁ hb₂ hm₁ hm₂, ?_, ?_⟩
        · change (1 + D₁.calls + D₂.calls) + 1 = _
          change D₁.calls + 1 = R₁.length at hc₁
          change D₂.calls + 1 = R₂.length at hc₂
          omega
        · rw [← hsum]
          simp only [mergeData, List.length_append, List.length_map, List.length_cons,
            List.length_nil]
          change D₁.edges.length + 1 = R₁.length at he₁
          change D₂.edges.length + 1 = R₂.length at he₂
          omega

/-- The full-vertex cut tree runs with support-only fuel. -/
def fullTree (engine : Paper2.LeastCutEngine) {n : Nat} (root : Fin n)
    (es : Graph n) : TreeData n :=
  buildTree engine root es (List.finRange n) n

theorem full_tree_certificate (engine : Paper2.LeastCutEngine) {n : Nat}
    (root : Fin n) (es : Graph n) :
    BasisSpec (List.finRange n) (fullTree engine root es) ∧
    MinimumEdges es (fullTree engine root es) ∧
    (fullTree engine root es).calls + 1 = n ∧
    (fullTree engine root es).edges.length + 1 = n := by
  have hne : List.finRange n ≠ [] := by
    intro he
    have hm := List.mem_finRange root
    simp [he] at hm
  simpa only [fullTree, List.length_finRange] using
    build_tree_certificate engine root es (List.finRange n) n
      (List.nodup_finRange n) hne (by simp)

theorem full_tree_projection (engine : Paper2.LeastCutEngine) {n : Nat}
    (root : Fin n) (es : Graph n) (v : Fin n) :
    (fullTree engine root es).projection v = v :=
  (full_tree_certificate engine root es).1.project_fixed v (List.mem_finRange v)

theorem full_tree_call_count (engine : Paper2.LeastCutEngine) {n : Nat}
    (root : Fin n) (es : Graph n) : (fullTree engine root es).calls = n - 1 := by
  have h := (full_tree_certificate engine root es).2.2.1
  omega

theorem full_tree_edge_count (engine : Paper2.LeastCutEngine) {n : Nat}
    (root : Fin n) (es : Graph n) : (fullTree engine root es).edges.length = n - 1 := by
  have h := (full_tree_certificate engine root es).2.2.2
  omega

end Paper2Math.GomoryHu
