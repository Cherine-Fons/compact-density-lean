import Paper2Math.CopyEnumeration
import Paper2Math.RealMatchingPolytope
import OAI.Combinatorics.PerfectMatching.OddCuts

/-!
The loopless finite multigraph and Boolean f-matchings are exactly the original
Paper2 copy objects. Every parallel copy keeps its original support position and
local index. Convex-law lists below are proof witnesses, not execution data.
-/
noncomputable section
open scoped BigOperators
open OAI.MatchingEntropy
namespace Paper2Math
open Paper2

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def IsCapacityMatching (G : LooplessGraph V E) (f : V → Nat) (M : Finset E) : Prop :=
  ∀ v, (M.filter (G.Incident v)).card ≤ f v

abbrev CapacityMatching (G : LooplessGraph V E) (f : V → Nat) :=
  {M : Finset E // IsCapacityMatching G f M}

def copyGraph {n : Nat} (es : List (SupportEdge n)) :
    LooplessGraph (Fin n) (GraphCopy es) where
  left c := (unitCopyRecord es c).u
  right c := (unitCopyRecord es c).v
  loopless c := by
    intro h
    have ho := (unitCopyRecord es c).oriented
    have he := congrArg Fin.val h
    omega

def selectionOfFinset {n : Nat} {es : List (SupportEdge n)}
    (M : Finset (GraphCopy es)) : GraphCopySelection es := fun c => decide (c ∈ M)

theorem copy_graph_incident {n : Nat} (es : List (SupportEdge n))
    (v : Fin n) (c : GraphCopy es) :
    (copyGraph es).Incident v c ↔ copyIncident es v c = true := by
  simp [copyGraph, LooplessGraph.Incident, copyIncident]

theorem finset_selection_degree {n : Nat} (es : List (SupportEdge n))
    (M : Finset (GraphCopy es)) (v : Fin n) :
    selectedCopyDegree es (selectionOfFinset M) v =
      (M.filter ((copyGraph es).Incident v)).card := by
  unfold selectedCopyDegree
  rw [← copy_set_card]
  congr 1
  ext c
  simp [selectionOfFinset, copy_graph_incident]

theorem finset_selection_is_f_matching {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (M : CapacityMatching (copyGraph es) f) :
    IsFMatching es f (selectionOfFinset M.val) := by
  intro v
  rw [finset_selection_degree]
  exact M.property v

theorem copy_graph_degree_real_mass {n : Nat} (es : List (SupportEdge n))
    (x : GraphCopy es → ℝ) (v : Fin n) :
    (copyGraph es).degree x v = realCopyMass es x (copyIncident es v) := by
  unfold LooplessGraph.degree realCopyMass
  rw [sum_copy_filter]
  apply Finset.sum_congr rfl
  intro c _
  simp [copy_graph_incident]

theorem univ_list_sum {I A : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid A]
    (g : I → A) : ((Finset.univ.toList).map g).sum = ∑ i, g i := by
  simp

/-- A genuine finite probability law on capacitated matchings becomes the
actual finite list of real-weight copy selections used by the paper. -/
theorem capacity_matching_law_to_real_mixture {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → CapacityMatching (copyGraph es) f) (p : I → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (x : GraphCopy es → ℝ)
    (hmarg : ∀ c, (∑ i, p i * (if c ∈ (M i).val then 1 else 0)) = x c) :
    InRealMatchingConvexHull es f x := by
  let w : RealFractionalColoringWeights es := Finset.univ.toList.map
    (fun i => (selectionOfFinset (M i).val, p i))
  refine ⟨w, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨hp0 i, finset_selection_is_f_matching es f (M i)⟩
  · change ((Finset.univ.toList.map fun i => (selectionOfFinset (M i).val, p i)).map
      Prod.snd).sum = 1
    rw [List.map_map]
    change ((Finset.univ.toList.map p).sum) = 1
    rw [univ_list_sum]
    exact hp1
  · intro c
    change ((Finset.univ.toList.map fun i => (selectionOfFinset (M i).val, p i)).map
      (fun q => if q.1 c then q.2 else 0)).sum = x c
    rw [List.map_map]
    change ((Finset.univ.toList.map fun i => if selectionOfFinset (M i).val c then p i else 0).sum) = x c
    rw [univ_list_sum]
    simpa [selectionOfFinset, mul_ite] using hmarg c

end Paper2Math
