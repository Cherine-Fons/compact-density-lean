import Paper2Math.GRRealOracle
import Paper2.ParityCutSolver
import Mathlib.Data.List.Nodup

/-! Nonnegative real cut capacities, exact contractions, and ordinary least-cut
oracles. The ordinary oracle is the only computational primitive; its least-cut
contract is consistent because finite real submodular minimizers have a least
member. No real maximum-flow execution or bit encoding is claimed here. -/
noncomputable section
namespace Paper2Math.GRReal
open Paper2 Paper2.GR

structure Edge (V : Type) where
  left : V
  right : V
  capacity : ℝ
  nonnegative : 0 ≤ capacity

def edgeValue {V : Type} (U : V → Bool) (e : Edge V) : ℝ :=
  if xor (U e.left) (U e.right) then e.capacity else 0

def capacity {V : Type} (es : List (Edge V)) (U : V → Bool) : ℝ :=
  (es.map (edgeValue U)).sum

def mapEdge {V W : Type} (f : V → W) (e : Edge V) : Edge W :=
  ⟨f e.left, f e.right, e.capacity, e.nonnegative⟩

theorem capacity_map {V W : Type} (f : V → W) (es : List (Edge V)) (U : W → Bool) :
    capacity (es.map (mapEdge f)) U = capacity es (fun v => U (f v)) := by
  unfold capacity
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro e _
  rfl

theorem loop_zero {V : Type} (U : V → Bool) (v : V) (a : ℝ) (ha : 0 ≤ a) :
    edgeValue U ⟨v, v, a, ha⟩ = 0 := by
  cases h : U v <;> simp [edgeValue, h]

theorem capacity_nonnegative {V : Type} (es : List (Edge V)) (U : V → Bool) :
    0 ≤ capacity es U := by
  induction es with
  | nil => simp [capacity]
  | cons e es ih =>
    have he : 0 ≤ edgeValue U e := by
      unfold edgeValue
      split <;> simp_all [e.nonnegative]
    simp only [capacity, List.map_cons, List.sum_cons] at *
    linarith

theorem edge_submodular {V : Type} (e : Edge V) (U W : V → Bool) :
    edgeValue (fun v => U v && W v) e + edgeValue (fun v => U v || W v) e ≤
      edgeValue U e + edgeValue W e := by
  have hn := e.nonnegative
  cases hu : U e.left <;> cases hv : U e.right <;>
    cases hw : W e.left <;> cases hx : W e.right <;>
    simp [edgeValue, hu, hv, hw, hx] <;> linarith

theorem capacity_submodular {V : Type} (es : List (Edge V)) (U W : V → Bool) :
    capacity es (fun v => U v && W v) + capacity es (fun v => U v || W v) ≤
      capacity es U + capacity es W := by
  induction es with
  | nil => simp [capacity]
  | cons e es ih =>
    have he := edge_submodular e U W
    simp only [capacity, List.map_cons, List.sum_cons] at *
    linarith

theorem cut_objective_submodular {n : Nat} (es : List (Edge (Fin n)))
    (C : Shore n → Prop) : Submodular C (capacity es) := by
  intro U W _ _
  exact capacity_submodular es U W

/-- Least ordinary source shore exists for arbitrary nonnegative real capacities. -/
theorem least_source_cut_exists {n : Nat} (es : List (Edge (Fin n)))
    (s t : Fin n) (hst : s ≠ t) :
    ∃ U, LeastMinimizer (ForcedFamily [s] [t]) (capacity es) U := by
  apply least_minimizer_exists (forced_family_lattice [s] [t])
    (cut_objective_submodular es _)
  exact (forced_family_nonempty_iff [s] [t]).mpr (by
    intro v hv hw
    simp only [List.mem_singleton] at hv hw
    exact hst (hv.symm.trans hw))

structure LeastCutEngine where
  solve : {n : Nat} → List (Edge (Fin n)) → Fin n → Fin n → Shore n
  correct : ∀ {n : Nat} (es : List (Edge (Fin n))) (s t : Fin n), s ≠ t →
    LeastMinimizer (ForcedFamily [s] [t]) (capacity es) (solve es s t)

/-- This proves the ordinary oracle contract is inhabited. Enumeration is used
only for semantic existence, never charged as an efficient real cut engine. -/
def existenceCutEngine : LeastCutEngine where
  solve := fun es s t => if hst : s ≠ t then
    Classical.choose (least_source_cut_exists es s t hst) else fun _ => false
  correct := by
    intro n es s t hst
    simpa only [dite_eq_left hst] using
      Classical.choose_spec (least_source_cut_exists es s t hst)

def forcedCutEdges {n : Nat} (es : List (Edge (Fin n))) (I O : List (Fin n)) :
    List (Edge (ContractVertex I O)) :=
  es.map (mapEdge (fun v => contractRoutedVertex I O (.original v)))

def encodedForcedCutEdges {n : Nat} (es : List (Edge (Fin n))) (I O : List (Fin n)) :
    List (Edge (Fin (contractEnumeration I O).vertices.length)) :=
  (forcedCutEdges es I O).map (mapEdge (contractEnumeration I O).encode)

theorem forced_cut_lift_value {n : Nat} (es : List (Edge (Fin n))) (I O : List (Fin n))
    (X : ContractVertex I O → Bool) :
    capacity (forcedCutEdges es I O) X = capacity es (liftShore I O X) := by
  rw [forcedCutEdges, capacity_map]
  rfl

theorem encoded_forced_cut_lift_value {n : Nat} (es : List (Edge (Fin n)))
    (I O : List (Fin n)) (X : Shore (contractEnumeration I O).vertices.length) :
    capacity (encodedForcedCutEdges es I O) X =
      capacity es (liftShore I O ((contractEnumeration I O).decodeShore X)) := by
  rw [encodedForcedCutEdges, capacity_map]
  exact forced_cut_lift_value es I O _

theorem forced_cut_descend_value {n : Nat} (es : List (Edge (Fin n))) (I O : List (Fin n))
    (U : Shore n) (hU : ForcedFamily I O U) :
    capacity (encodedForcedCutEdges es I O)
      ((contractEnumeration I O).encodeShore (descendShore I O U)) = capacity es U := by
  rw [encoded_forced_cut_lift_value, VertexEnumeration.decode_encode_shore,
    lift_descend_shore I O U hU.1 hU.2]

theorem contraction_edge_count {n : Nat} (es : List (Edge (Fin n))) (I O : List (Fin n)) :
    (encodedForcedCutEdges es I O).length = es.length := by
  simp [encodedForcedCutEdges, forcedCutEdges]

/-- With actual forced source and sink vertices, contraction never enlarges
an ordinary cut instance. There are no phantom free vertices. -/
theorem contraction_vertex_count_le {n : Nat} (I O : List (Fin n))
    (s t : Fin n) (hi : s ∈ I) (ho : t ∈ O) (hd : ForcedDisjoint I O) :
    (contractEnumeration I O).vertices.length ≤ n := by
  have hst : s ≠ t := by
    intro he
    exact hd s hi (he ▸ ho)
  let rep : ContractVertex I O → Fin n
    | .source => s
    | .sink => t
    | .free v => v.val
  have hinj : Function.Injective rep := by
    intro u v h
    cases u with
    | source =>
      cases v with
      | source => rfl
      | sink => exact False.elim (hst h)
      | free v =>
        change s = v.val at h
        exact False.elim (v.property.1 (h ▸ hi))
    | sink =>
      cases v with
      | source => exact False.elim (hst h.symm)
      | sink => rfl
      | free v =>
        change t = v.val at h
        exact False.elim (v.property.2 (h ▸ ho))
    | free u =>
      cases v with
      | source =>
        change u.val = s at h
        exact False.elim (u.property.1 (h.symm ▸ hi))
      | sink =>
        change u.val = t at h
        exact False.elim (u.property.2 (h.symm ▸ ho))
      | free v => exact congrArg ContractVertex.free (Subtype.ext h)
  have hnd : ((contractEnumeration I O).vertices.map rep).Nodup :=
    List.Nodup.map hinj (contractEnumeration I O).nodup
  have hl := hnd.length_le_of_subset (l₂ := List.finRange n) (by
    intro v _
    exact List.mem_finRange v)
  simpa only [List.length_map, List.length_finRange] using hl

/-- An inclusionwise least ordinary cut lifts to the least forced minimizer.
Both cut value and the least-shore tie convention survive contraction. -/
theorem least_cut_gives_forced_minimum {n : Nat} (es : List (Edge (Fin n)))
    (I O : List (Fin n)) (hd : ForcedDisjoint I O)
    (X : Shore (contractEnumeration I O).vertices.length)
    (hX : LeastMinimizer
      (ForcedFamily [(contractEnumeration I O).encode .source]
        [(contractEnumeration I O).encode .sink])
      (capacity (encodedForcedCutEdges es I O)) X) :
    LeastMinimizer (ForcedFamily I O) (capacity es)
      (liftShore I O ((contractEnumeration I O).decodeShore X)) := by
  let E := contractEnumeration I O
  let U := liftShore I O (E.decodeShore X)
  have hsource : ContractSourceShore (E.decodeShore X) :=
    ⟨hX.1.1 _ (by simp [E]), hX.1.2 _ (by simp [E])⟩
  have hU : ForcedFamily I O U :=
    ⟨lift_forced_inside I O _ hsource, lift_forced_outside I O hd _ hsource⟩
  have hmin : ∀ W, ForcedFamily I O W → capacity es U ≤ capacity es W := by
    intro W hW
    have hy : ForcedFamily [E.encode .source] [E.encode .sink]
        (E.encodeShore (descendShore I O W)) := by
      constructor <;> intro v hv <;> simp only [List.mem_singleton] at hv <;> subst v
      · simp [VertexEnumeration.encodeShore, VertexEnumeration.decode_encode, descendShore]
      · simp [VertexEnumeration.encodeShore, VertexEnumeration.decode_encode, descendShore]
    have hm := hX.2.1 (E.encodeShore (descendShore I O W)) hy
    rw [encoded_forced_cut_lift_value, forced_cut_descend_value es I O W hW] at hm
    exact hm
  refine ⟨hU, hmin, ?_⟩
  intro W hW heq v hv
  let Y := E.encodeShore (descendShore I O W)
  have hy : ForcedFamily [E.encode .source] [E.encode .sink] Y := by
    constructor <;> intro w hw <;> simp only [List.mem_singleton] at hw <;> subst w
    · simp [Y, VertexEnumeration.encodeShore, VertexEnumeration.decode_encode, descendShore]
    · simp [Y, VertexEnumeration.encodeShore, VertexEnumeration.decode_encode, descendShore]
  have heq' : capacity (encodedForcedCutEdges es I O) Y =
      capacity (encodedForcedCutEdges es I O) X := by
    rw [show Y = E.encodeShore (descendShore I O W) from rfl,
      forced_cut_descend_value es I O W hW, encoded_forced_cut_lift_value]
    exact heq
  have hins := hX.2.2 Y hy heq' (E.encode (contractRoutedVertex I O (.original v))) hv
  change liftShore I O (E.decodeShore (E.encodeShore (descendShore I O W))) v = true at hins
  rw [VertexEnumeration.decode_encode_shore, lift_descend_shore I O W hW.1 hW.2] at hins
  exact hins

/-- A feasible forced subproblem performs exactly one ordinary cut call;
inconsistent forced memberships perform none. -/
def forcedCutSolver (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (I O : List (Fin n)) : Option (Shore n) × Nat :=
  if ForcedDisjoint I O then
    let E := contractEnumeration I O
    let X := engine.solve (encodedForcedCutEdges es I O) (E.encode .source) (E.encode .sink)
    (some (liftShore I O (E.decodeShore X)), 1)
  else (none, 0)

theorem forced_cut_solver_calls (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (I O : List (Fin n)) :
    (forcedCutSolver engine es I O).2 ≤ 1 := by
  unfold forcedCutSolver
  split <;> simp

theorem forced_cut_solver_none_iff (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (I O : List (Fin n)) :
    (forcedCutSolver engine es I O).1 = none ↔ ¬ ∃ U, ForcedFamily I O U := by
  rw [forced_family_nonempty_iff]
  unfold forcedCutSolver
  split <;> simp_all

theorem forced_cut_solver_correct (engine : LeastCutEngine) {n : Nat}
    (es : List (Edge (Fin n))) (I O : List (Fin n)) (U : Shore n)
    (hU : (forcedCutSolver engine es I O).1 = some U) :
    LeastMinimizer (ForcedFamily I O) (capacity es) U := by
  unfold forcedCutSolver at hU
  split at hU
  · rename_i hd
    cases hU
    exact least_cut_gives_forced_minimum es I O hd _
      (engine.correct _ _ _ (contracted_source_sink_distinct I O))
  · simp at hU

end Paper2Math.GRReal
