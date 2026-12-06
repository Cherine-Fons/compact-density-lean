import OAI.Combinatorics.PerfectMatching.Polytope

/-!
Ordinary (not necessarily perfect) matching polytope, derived from the
kernel-checked perfect matching theorem by the doubled-graph construction.
Parallel edges retain their original identities throughout.
-/

noncomputable section
open scoped BigOperators
open OAI.MatchingEntropy

namespace Paper2Math
namespace Ordinary

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def IsMatching (G : LooplessGraph V E) (M : Finset E) : Prop :=
  ∀ v, (M.filter (G.Incident v)).card ≤ 1

abbrev Matching (G : LooplessGraph V E) := {M : Finset E // IsMatching G M}

instance matchingFintype (G : LooplessGraph V E) : Fintype (Matching G) :=
  Fintype.ofFinite _

def indicator (G : LooplessGraph V E) (M : Matching G) (e : E) : ℝ :=
  if e ∈ M.val then 1 else 0

def internalMass (G : LooplessGraph V E) (x : E → ℝ) (U : Finset V) : ℝ :=
  ∑ e, if G.left e ∈ U ∧ G.right e ∈ U then x e else 0

def Constraints (G : LooplessGraph V E) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ v, G.degree x v ≤ 1) ∧
    ∀ U : Finset V, internalMass G x U ≤ (U.card / 2 : Nat)

def doubled (G : LooplessGraph V E) : LooplessGraph (V × Bool) ((E × Bool) ⊕ V) where
  left
    | .inl (e,b) => (G.left e,b)
    | .inr v => (v,false)
  right
    | .inl (e,b) => (G.right e,b)
    | .inr v => (v,true)
  loopless e := by
    cases e with
    | inl p =>
      intro h
      exact G.loopless p.1 (congrArg Prod.fst h)
    | inr v => simp

def doubledWeight (G : LooplessGraph V E) (x : E → ℝ) : ((E × Bool) ⊕ V) → ℝ
  | .inl (e,_) => x e
  | .inr v => 1 - G.degree x v

def onlyFalse (S : Finset (V × Bool)) : Finset V :=
  Finset.univ.filter fun v => (v,false) ∈ S ∧ (v,true) ∉ S

def onlyTrue (S : Finset (V × Bool)) : Finset V :=
  Finset.univ.filter fun v => (v,false) ∉ S ∧ (v,true) ∈ S

def both (S : Finset (V × Bool)) : Finset V :=
  Finset.univ.filter fun v => (v,false) ∈ S ∧ (v,true) ∈ S

def neither (S : Finset (V × Bool)) : Finset V :=
  Finset.univ.filter fun v => (v,false) ∉ S ∧ (v,true) ∉ S

@[simp] theorem mem_onlyFalse (S : Finset (V × Bool)) (v : V) :
    v ∈ onlyFalse S ↔ (v,false) ∈ S ∧ (v,true) ∉ S := by simp [onlyFalse]
@[simp] theorem mem_onlyTrue (S : Finset (V × Bool)) (v : V) :
    v ∈ onlyTrue S ↔ (v,false) ∉ S ∧ (v,true) ∈ S := by simp [onlyTrue]
@[simp] theorem mem_both (S : Finset (V × Bool)) (v : V) :
    v ∈ both S ↔ (v,false) ∈ S ∧ (v,true) ∈ S := by simp [both]
@[simp] theorem mem_neither (S : Finset (V × Bool)) (v : V) :
    v ∈ neither S ↔ (v,false) ∉ S ∧ (v,true) ∉ S := by simp [neither]

theorem card_decompose (S : Finset (V × Bool)) :
    S.card = 2 * (both S).card + (onlyFalse S).card + (onlyTrue S).card := by
  have hs : (Finset.univ.filter fun p : V × Bool => p ∈ S) = S := by ext; simp
  conv_lhs => rw [← hs, Finset.card_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [both, onlyFalse, onlyTrue, Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hf : (v,false) ∈ S <;> by_cases ht : (v,true) ∈ S <;> simp [hf,ht]

omit [DecidableEq E] in
theorem doubled_degree (G : LooplessGraph V E) (x : E → ℝ) (v : V) (b : Bool) :
    (doubled G).degree (doubledWeight G x) (v,b) = 1 := by
  unfold LooplessGraph.degree
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, LooplessGraph.Incident, doubled, doubledWeight,
    Prod.mk.injEq]
  cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, or_false, false_or, ite_true, ite_false, zero_add, add_zero, Finset.sum_ite_eq', Finset.mem_univ]
  all_goals
    change G.degree x v + (1 - G.degree x v) = 1
    ring

omit [Fintype V] [DecidableEq E] in
/-- Degree mass is counted once at each selected endpoint. -/
theorem sum_degree (G : LooplessGraph V E) (x : E → ℝ) (U : Finset V) :
    (∑ v ∈ U, G.degree x v) =
      ∑ e, ((if G.left e ∈ U then x e else 0) + (if G.right e ∈ U then x e else 0)) := by
  simp only [LooplessGraph.degree]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hi (v : V) : (if G.Incident v e then x e else 0) =
      (if G.left e = v then x e else 0) + (if G.right e = v then x e else 0) := by
    by_cases hl : G.left e=v <;> by_cases hr : G.right e=v
    · exact (G.loopless e (hl.trans hr.symm)).elim
    all_goals simp [LooplessGraph.Incident,hl,hr]
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  simp

omit [DecidableEq E] in
/-- The terms left after subtracting the two exclusive internal masses are
nonnegative. This exact identity is the odd-cut part of the doubling proof. -/
theorem doubled_cut_identity (G : LooplessGraph V E) (x : E → ℝ)
    (S : Finset (V × Bool)) :
    (doubled G).cutMass (doubledWeight G x) S =
      (onlyFalse S).card + (onlyTrue S).card -
        2 * internalMass G x (onlyFalse S) - 2 * internalMass G x (onlyTrue S) +
      2 * (∑ e, if (G.left e ∈ both S ∧ G.right e ∈ neither S) ∨
        (G.left e ∈ neither S ∧ G.right e ∈ both S) then x e else 0) := by
  classical
  have hc : ∀ v, (doubled G).Crosses S (Sum.inr v) ↔
      v ∈ onlyFalse S ∨ v ∈ onlyTrue S := by
    intro v
    simp [LooplessGraph.Crosses, doubled, onlyFalse, onlyTrue]
  have hd : Disjoint (onlyFalse S) (onlyTrue S) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    exact (mem_onlyTrue S v).mp hw |>.1 ((mem_onlyFalse S v).mp hv).1
  have hbridge : (∑ v, if (doubled G).Crosses S (Sum.inr v)
      then 1-G.degree x v else 0) =
      (onlyFalse S).card + (onlyTrue S).card -
        (∑ v ∈ onlyFalse S, G.degree x v) - (∑ v ∈ onlyTrue S, G.degree x v) := by
    simp_rw [hc]
    have he : (∑ v, if v ∈ onlyFalse S ∨ v ∈ onlyTrue S then 1-G.degree x v else 0) =
        ∑ v ∈ onlyFalse S ∪ onlyTrue S, (1-G.degree x v) := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    rw [he, Finset.sum_union hd]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  simp only [LooplessGraph.cutMass, LooplessGraph.cut, Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  change (∑ p : E × Bool, if (doubled G).Crosses S (.inl p) then x p.1 else 0) +
    (∑ v, if (doubled G).Crosses S (.inr v) then 1-G.degree x v else 0) = _
  rw [hbridge, sum_degree, sum_degree, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, internalMass]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have he (e : E) :
      (if (doubled G).Crosses S (.inl (e,true)) then x e else 0) +
      (if (doubled G).Crosses S (.inl (e,false)) then x e else 0) -
      ((if G.left e ∈ onlyFalse S then x e else 0) +
        (if G.right e ∈ onlyFalse S then x e else 0)) -
      ((if G.left e ∈ onlyTrue S then x e else 0) +
        (if G.right e ∈ onlyTrue S then x e else 0)) =
      -(2*(if G.left e ∈ onlyFalse S ∧ G.right e ∈ onlyFalse S then x e else 0)) -
      2*(if G.left e ∈ onlyTrue S ∧ G.right e ∈ onlyTrue S then x e else 0) +
      2*(if (G.left e ∈ both S ∧ G.right e ∈ neither S) ∨
        (G.left e ∈ neither S ∧ G.right e ∈ both S) then x e else 0) := by
    by_cases hlf : (G.left e,false) ∈ S <;>
      by_cases hlt : (G.left e,true) ∈ S <;>
      by_cases hrf : (G.right e,false) ∈ S <;>
      by_cases hrt : (G.right e,true) ∈ S <;>
      simp [LooplessGraph.Crosses,doubled,hlf,hlt,hrf,hrt] <;> ring
  have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun e _ => he e)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib] at hh
  simp only [Finset.sum_add_distrib] at ⊢
  linarith

omit [DecidableEq E] in
theorem doubled_constraints (G : LooplessGraph V E) (x : E → ℝ)
    (hx : Constraints G x) :
    doubledWeight G x ∈ (doubled G).constraintPolytope := by
  refine ⟨?_,?_,?_⟩
  · intro e
    cases e with
    | inl p => exact hx.1 p.1
    | inr v => exact sub_nonneg.mpr (hx.2.1 v)
  · rintro ⟨v,b⟩
    exact doubled_degree G x v b
  · intro S hodd
    rw [doubled_cut_identity]
    have hp := hx.2.2 (onlyFalse S)
    have hq := hx.2.2 (onlyTrue S)
    have hnon : 0 ≤ ∑ e, if (G.left e ∈ both S ∧ G.right e ∈ neither S) ∨
        (G.left e ∈ neither S ∧ G.right e ∈ both S) then x e else 0 :=
      Finset.sum_nonneg fun e _ => by split <;> simp [hx.1]
    have hnat : 2*((onlyFalse S).card/2)+2*((onlyTrue S).card/2)+1 ≤
        (onlyFalse S).card+(onlyTrue S).card := by
      have hc := card_decompose S
      rw [Nat.odd_iff] at hodd
      omega
    have hr : (2 : ℝ)*((onlyFalse S).card/2 : Nat)+
        2*((onlyTrue S).card/2 : Nat)+1 ≤ (onlyFalse S).card+(onlyTrue S).card := by
      exact_mod_cast hnat
    linarith

/-- Restriction to the first layer takes every perfect matching of the doubled
graph to an actual ordinary matching of the original multigraph. -/
def project (G : LooplessGraph V E) (M : (doubled G).Matching) : Matching G := by
  classical
  refine ⟨Finset.univ.filter (fun e => Sum.inl (e,false) ∈ M.val),?_⟩
  intro v
  apply Finset.card_le_one.mpr
  intro e he f hf
  have he' : Sum.inl (e,false) ∈ M.val ∧ (doubled G).Incident (v,false) (Sum.inl (e,false)) := by
    simpa [doubled, LooplessGraph.Incident] using he
  have hf' : Sum.inl (f,false) ∈ M.val ∧ (doubled G).Incident (v,false) (Sum.inl (f,false)) := by
    simpa [doubled, LooplessGraph.Incident] using hf
  obtain ⟨a,ha,hu⟩ := M.property (v,false)
  exact Prod.mk.inj (Sum.inl.inj ((hu _ he').trans (hu _ hf').symm)) |>.1

omit [Fintype V] in
@[simp] theorem indicator_project (G : LooplessGraph V E)
    (M : (doubled G).Matching) (e : E) :
    indicator G (project G M) e = (doubled G).indicator M (.inl (e,false)) := by
  simp [indicator,project,LooplessGraph.indicator]

/-- The full ordinary matching convex-hull sufficiency theorem, with no
matching-polytope premise left over. -/
theorem constraints_mem_convexHull (G : LooplessGraph V E) (x : E → ℝ)
    (hx : Constraints G x) : x ∈ convexHull ℝ (Set.range (indicator G)) := by
  have heven : Even (Fintype.card (V × Bool)) := by
    simp [Fintype.card_prod]
  have hy : doubledWeight G x ∈ (doubled G).polytope := by
    rw [(doubled G).polytope_eq_constraints heven]
    exact doubled_constraints G x hx
  obtain ⟨p,hp,hmean⟩ := ((doubled G).mem_polytope_iff (doubledWeight G x)).mp hy
  have h := (convex_convexHull ℝ (Set.range (indicator G))).sum_mem
    (fun M _ => hp.1 M) hp.2
    (fun M _ => subset_convexHull ℝ _ (Set.mem_range_self (project G M)))
  have he : (∑ M, p M • indicator G (project G M)) = x := by
    ext e
    have hh := congrFun hmean (Sum.inl (e,false))
    simpa [LooplessGraph.mean, doubledWeight] using hh
  simpa only [he] using h

end Ordinary
end Paper2Math
