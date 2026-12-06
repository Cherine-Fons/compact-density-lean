import Paper2Math.CapacitatedGraph
import Paper2Math.CopyGraphBridge

/-!
Every odd-set constraint of the actual slot/incidence graph is proved here.
A partially selected original slot block is handled by the real degree proof.
An unsplit shore is identified exactly with the rational Tutte subdivision
shore, whose complete floor constraints were already proved in Std.
-/
noncomputable section
open scoped BigOperators
open OAI.MatchingEntropy
open Paper2
namespace Paper2Math.Capacitated

abbrev PaperVertex {n : Nat} (G : CompactInstance n) := Vertex (E:=GraphCopy G.support) G.capacity

def projectedShore {n : Nat} (G : CompactInstance n) (S : Finset (PaperVertex G)) :
    SubdivisionVertex G.support → Bool
  | .inl v => decide (slotCount G.capacity S v=G.capacity v)
  | .inr (c,b) => decide ((Sum.inr (c,b) : PaperVertex G)∈S)

def UnsplitShore {n : Nat} (G : CompactInstance n) (S : Finset (PaperVertex G)) : Prop :=
  ∀ v, slotCount G.capacity S v=0 ∨ slotCount G.capacity S v=G.capacity v

theorem unsplit_slot_count {n : Nat} (G : CompactInstance n) (S : Finset (PaperVertex G))
    (hS : UnsplitShore G S) (v : Fin n) :
    slotCount G.capacity S v = if projectedShore G S (.inl v) then G.capacity v else 0 := by
  obtain h | h := hS v
  · simp [projectedShore,h]
  · simp [projectedShore,h]

private theorem shore_capacity_fintype {n : Nat} (G : CompactInstance n) (U : Shore n) :
    shoreCapacity G U=∑v,if U v then G.capacity v else 0 := by
  unfold shoreCapacity selectedVertices
  rw [← List.sum_toFinset _ ((List.nodup_finRange n).filter U)]
  simp [List.toFinset_filter,Finset.sum_filter]

theorem unsplit_shore_card {n : Nat} (G : CompactInstance n) (S : Finset (PaperVertex G))
    (hS : UnsplitShore G S) :
    S.card=subdivisionShoreCapacity G (projectedShore G S) := by
  rw [shore_card_formula,subdivision_shore_capacity_formula,shore_capacity_fintype,sum_all_unit_copies]
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    exact unsplit_slot_count G S hS v
  · apply Finset.sum_congr rfl
    intro c _
    by_cases hf : (Sum.inr (c,false):PaperVertex G)∈S <;>
      by_cases ht : (Sum.inr (c,true):PaperVertex G)∈S <;> simp [projectedShore,hf,ht]

private theorem unsplit_share {n : Nat} (G : CompactInstance n) (S : Finset (PaperVertex G))
    (hS : UnsplitShore G S) (v : Fin n) (x : ℝ) :
    (slotCount G.capacity S v:ℝ)*(x/G.capacity v)=
      if projectedShore G S (.inl v) then x else 0 := by
  rw [unsplit_slot_count G S hS v]
  have hn : (G.capacity v:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (G.capacity_pos v)
  split <;> simp [hn,div_eq_mul_inv,mul_left_comm]

/- Unsplit induced mass is exactly the cast of the rational subdivision mass. -/
theorem unsplit_shore_mass {n : Nat} (G : CompactInstance n) (x : GraphCopy G.support → Rat)
    (S : Finset (PaperVertex G)) (hS : UnsplitShore G S) :
    Ordinary.internalMass (graph (copyGraph G.support) G.capacity)
      (weight (copyGraph G.support) G.capacity (fun c => (x c:ℝ))) S=
      (subdivisionShoreMass G.support x (projectedShore G S):ℝ) := by
  rw [internal_mass_formula,subdivision_shore_mass_formula,sum_all_unit_copies,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [copyGraph,unsplit_share G S hS]
  by_cases hf : (Sum.inr (c,false):PaperVertex G)∈S <;>
    by_cases ht : (Sum.inr (c,true):PaperVertex G)∈S <;>
    by_cases hu : slotCount G.capacity S (unitCopyRecord G.support c).u=G.capacity (unitCopyRecord G.support c).u <;>
    by_cases hv : slotCount G.capacity S (unitCopyRecord G.support c).v=G.capacity (unitCopyRecord G.support c).v <;>
    simp [subdivisionEdgeMass,projectedShore,hf,ht,hu,hv]

/- Complete odd/floor constraints on the concrete cloned graph. -/
theorem paper_gadget_floor_constraints {n : Nat} (G : CompactInstance n)
    (x : GraphCopy G.support → Rat) (hx : MatchingPolytopeConstraints G x)
    (S : Finset (PaperVertex G)) :
    Ordinary.internalMass (graph (copyGraph G.support) G.capacity)
      (weight (copyGraph G.support) G.capacity (fun c => (x c:ℝ))) S≤(S.card/2:Nat) := by
  have hxr := matching_polytope_constraints_cast G x hx
  have hd : ∀v,(copyGraph G.support).degree (fun c => (x c:ℝ)) v≤G.capacity v := by
    intro v
    rw [copy_graph_degree_real_mass]
    exact hxr.2.1 v
  by_cases hS : UnsplitShore G S
  · rw [unsplit_shore_mass G x S hS,unsplit_shore_card G S hS]
    exact_mod_cast subdivision_floor_constraints G x hx (projectedShore G S)
  · have he : ∃v,0<slotCount G.capacity S v ∧ slotCount G.capacity S v<G.capacity v := by
      simp only [UnsplitShore,not_forall,not_or] at hS
      obtain ⟨v,h0,hf⟩ := hS
      exact ⟨v,by omega,lt_of_le_of_ne (slot_count_le G.capacity S v) hf⟩
    obtain ⟨v,hpos,hproper⟩ := he
    exact partial_shore_floor (copyGraph G.support) G.capacity G.capacity_pos
      (fun c => (x c:ℝ)) hxr.1 hd S v hpos hproper

/- The actual clone/incidence point meets every ordinary matching inequality.
No polytope or integrality premise remains in this reduction. -/
theorem paper_gadget_constraints {n : Nat} (G : CompactInstance n)
    (x : GraphCopy G.support → Rat) (hx : MatchingPolytopeConstraints G x) :
    Ordinary.Constraints (graph (copyGraph G.support) G.capacity)
      (weight (copyGraph G.support) G.capacity (fun c => (x c:ℝ))) := by
  have hxr := matching_polytope_constraints_cast G x hx
  refine ⟨weight_nonnegative _ _ _ hxr.1,?_,paper_gadget_floor_constraints G x hx⟩
  apply degree_le_one _ _ G.capacity_pos
  intro v
  rw [copy_graph_degree_real_mass]
  exact hxr.2.1 v

end Paper2Math.Capacitated
