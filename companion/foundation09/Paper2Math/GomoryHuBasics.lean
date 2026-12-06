import Paper2Math.GRRealTheorem

/-! The elementary cut identities used by the actual Gomory--Hu recursion.
The execution uses the frozen integer least-cut engine. Mathematical comparisons
are embedded into the reals for the later blossom-minimization interface. -/
noncomputable section
namespace Paper2Math.GomoryHu
open Paper2 Paper2.GR

abbrev Graph (n : Nat) := List (Cut.Edge (Fin n))
def cutValue {n : Nat} (es : Graph n) (U : Shore n) : ℝ := Cut.capacity es U

def MinimumCut {n : Nat} (f : Shore n → ℝ) (s t : Fin n) (U : Shore n) : Prop :=
  U s = true ∧ U t = false ∧ ∀ W, W s = true → W t = false → f U ≤ f W

def Symmetric {n : Nat} (f : Shore n → ℝ) : Prop := ∀ U, f (complement U) = f U

theorem cut_value_symmetric {n : Nat} (es : Graph n) : Symmetric (cutValue es) := by
  intro U
  unfold cutValue Cut.capacity
  congr 2
  apply List.map_congr_left
  intro e _
  cases hu : U e.left <;> cases hv : U e.right <;>
    simp [Cut.edgeValue, Cut.crosses, complement, hu, hv]

theorem cut_value_submodular {n : Nat} (es : Graph n) :
    GRReal.Submodular (fun _ : Shore n => True) (cutValue es) := by
  intro U W _ _
  have h := Cut.capacity_submodular es U W
  change ((Cut.capacity es (meet U W) : Nat) : ℝ) + Cut.capacity es (join U W) ≤
    Cut.capacity es U + Cut.capacity es W
  exact_mod_cast h

theorem minimum_cut_compare_separating {n : Nat} {f : Shore n → ℝ}
    (hsym : Symmetric f) {s t : Fin n} {U : Shore n} (hU : MinimumCut f s t U)
    (X : Shore n) (hX : X s ≠ X t) : f U ≤ f X := by
  cases hs : X s <;> cases ht : X t
  · exact False.elim (hX (hs.trans ht.symm))
  · have hh := hU.2.2 (complement X)
      (by simp [complement, hs]) (by simp [complement, ht])
    simpa only [hsym X] using hh
  · exact hU.2.2 X hs ht
  · exact False.elim (hX (hs.trans ht.symm))

/-- The cut oracle is the existing proved ordinary source-cut engine. -/
def ordinaryCut (engine : Paper2.LeastCutEngine) {n : Nat}
    (es : Graph n) (s t : Fin n) : Shore n :=
  engine.solve (Cut.directedImage es) s t

theorem ordinary_cut_correct (engine : Paper2.LeastCutEngine) {n : Nat}
    (es : Graph n) (s t : Fin n) (hst : s ≠ t) :
    MinimumCut (cutValue es) s t (ordinaryCut engine es s t) := by
  have h := engine.correct (Cut.directedImage es) s t hst
  refine ⟨h.1.1, h.1.2.1, ?_⟩
  intro W hw ht
  have hm := h.1.2.2 W hw ht
  simp only [Cut.directed_image_cut] at hm
  change ((Cut.capacity es (engine.solve (Cut.directedImage es) s t) : Nat) : ℝ) ≤
    Cut.capacity es W
  exact_mod_cast hm

/-- Collapsing the opposite shore to one original label retains the same vertex
universe and the same edge records; unused labels become isolated. -/
def collapse {n : Nat} (W : Shore n) (anchor : Fin n) (v : Fin n) : Fin n :=
  if W v then v else anchor

def contractGraph {n : Nat} (es : Graph n) (W : Shore n) (anchor : Fin n) : Graph n :=
  es.map (Cut.mapEdge (collapse W anchor))

def pullShore {n : Nat} (W : Shore n) (anchor : Fin n) (U : Shore n) : Shore n :=
  fun v => U (collapse W anchor v)

theorem contract_cut_value {n : Nat} (es : Graph n) (W : Shore n)
    (anchor : Fin n) (U : Shore n) :
    cutValue (contractGraph es W anchor) U = cutValue es (pullShore W anchor U) := by
  unfold cutValue contractGraph pullShore
  rw [Cut.capacity_map]

theorem contract_graph_edge_count {n : Nat} (es : Graph n) (W : Shore n) (anchor : Fin n) :
    (contractGraph es W anchor).length = es.length := by simp [contractGraph]

theorem collapse_inside {n : Nat} (W : Shore n) (anchor v : Fin n) (hv : W v = true) :
    collapse W anchor v = v := by simp [collapse, hv]

theorem collapse_outside {n : Nat} (W : Shore n) (anchor v : Fin n) (hv : W v = false) :
    collapse W anchor v = anchor := by simp [collapse, hv]

/-- Uncrossing an arbitrary candidate against a minimum cut never increases its
value. The replacement is constant on the opposite contracted shore. -/
theorem uncross_candidate {n : Nat} {f : Shore n → ℝ}
    (hsym : Symmetric f) (hsub : GRReal.Submodular (fun _ : Shore n => True) f)
    {s t : Fin n} {W : Shore n} (hW : MinimumCut f s t W)
    {u v : Fin n} (hu : W u = true) (hv : W v = true)
    (X : Shore n) (hXu : X u = true) (hXv : X v = false) :
    ∃ Y, Y u = true ∧ Y v = false ∧ pullShore W t Y = Y ∧ f Y ≤ f X := by
  cases ht : X t with
  | false =>
    let Y := meet X W
    refine ⟨Y, by simp [Y, meet, hXu, hu], by simp [Y, meet, hXv], ?_, ?_⟩
    · funext z
      cases hz : W z <;> simp [Y, pullShore, collapse, meet, hz, hW.2.1]
    · have hsm := hsub X W trivial trivial
      have hm := hW.2.2 (join X W)
        (by simp [join, hW.1]) (by simp [join, ht, hW.2.1])
      change f (meet X W) ≤ f X
      linarith
  | true =>
    let Y := complement (meet W (complement X))
    refine ⟨Y, by simp [Y, meet, complement, hu, hXu],
      by simp [Y, meet, complement, hv, hXv], ?_, ?_⟩
    · funext z
      cases hz : W z <;> simp [Y, pullShore, collapse, meet, complement, hz, hW.2.1]
    · have hsm := hsub W (complement X) trivial trivial
      have hm := hW.2.2 (join W (complement X))
        (by simp [join, hW.1]) (by simp [join, complement, ht, hW.2.1])
      rw [hsym] at hsm
      change f (complement (meet W (complement X))) ≤ f X
      rw [hsym]
      linarith

/-- A minimum cut in the contracted graph lifts to a true original minimum
between any two terminals on the retained shore. -/
theorem contraction_minimum_lifts {n : Nat} (es : Graph n)
    {s t : Fin n} {W : Shore n} (hW : MinimumCut (cutValue es) s t W)
    {u v : Fin n} (hu : W u = true) (hv : W v = true) (X : Shore n)
    (hX : MinimumCut (cutValue (contractGraph es W t)) u v X) :
    MinimumCut (cutValue es) u v (pullShore W t X) := by
  refine ⟨by simpa [pullShore, collapse, hu] using hX.1,
    by simpa [pullShore, collapse, hv] using hX.2.1, ?_⟩
  intro Z hZu hZv
  obtain ⟨Y, hyu, hyv, hfix, hle⟩ := uncross_candidate
    (cut_value_symmetric es) (cut_value_submodular es) hW hu hv Z hZu hZv
  have hm := hX.2.2 Y hyu hyv
  rw [contract_cut_value, contract_cut_value, hfix] at hm
  exact le_trans hm hle

theorem minimum_cut_complement {n : Nat} {f : Shore n → ℝ}
    (hsym : Symmetric f) {s t : Fin n} {W : Shore n}
    (hW : MinimumCut f s t W) : MinimumCut f t s (complement W) := by
  refine ⟨by simp [complement, hW.2.1], by simp [complement, hW.1], ?_⟩
  intro X hXt hXs
  have hh := hW.2.2 (complement X) (by simp [complement, hXs]) (by simp [complement, hXt])
  simpa only [hsym X, hsym W] using hh

def xorFold : List Bool → Bool
  | [] => false
  | a :: as => xor a (xorFold as)

theorem xor_fold_append (xs ys : List Bool) :
    xorFold (xs ++ ys) = xor (xorFold xs) (xorFold ys) := by
  induction xs with
  | nil => simp [xorFold]
  | cons x xs ih => simp only [List.cons_append, xorFold, ih, Bool.xor_assoc]

theorem xor_fold_false {α : Type} (xs : List α) (f : α → Bool)
    (hf : ∀ x ∈ xs, f x = false) : xorFold (xs.map f) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [xorFold, hf x (by simp), ih (by intro y hy; exact hf y (by simp [hy]))]

theorem xor_fold_true_exists {α : Type} (xs : List α) (f : α → Bool)
    (h : xorFold (xs.map f) = true) : ∃ x ∈ xs, f x = true := by
  by_contra hn
  have hf : ∀ x ∈ xs, f x = false := by
    intro x hx
    cases hh : f x with
    | false => rfl
    | true => exact False.elim (hn ⟨x, hx, hh⟩)
  rw [xor_fold_false xs f hf] at h
  cases h

end Paper2Math.GomoryHu
