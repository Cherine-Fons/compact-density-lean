import Paper2.FiniteVertexEncoding
import Paper2.GRParityReduction
import Paper2.FlowTermination

/-! Ordinary cut minimization under fixed vertex memberships, via actual
contraction and the proved least-source-shore max-flow/min-cut theorem. -/
namespace Paper2

def forcedCutEdges {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) :
    List (Cut.Edge (ContractVertex I O)) :=
  es.map (Cut.mapEdge (fun v => contractRoutedVertex I O (.original v)))

def encodedForcedCutEdges {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) :
    List (Cut.Edge (Fin (contractEnumeration I O).vertices.length)) :=
  (forcedCutEdges es I O).map (Cut.mapEdge (contractEnumeration I O).encode)

theorem forced_cut_lift_value {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n))
    (X : ContractVertex I O → Bool) :
    Cut.capacity (forcedCutEdges es I O) X = Cut.capacity es (liftShore I O X) := by
  rw [forcedCutEdges,Cut.capacity_map]
  rfl

theorem encoded_forced_cut_lift_value {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n))
    (X : Shore (contractEnumeration I O).vertices.length) :
    Cut.capacity (encodedForcedCutEdges es I O) X =
      Cut.capacity es (liftShore I O ((contractEnumeration I O).decodeShore X)) := by
  rw [encodedForcedCutEdges,Cut.capacity_map]
  exact forced_cut_lift_value es I O _

theorem forced_cut_descend_value {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n))
    (U : Shore n) (hU : GR.ForcedFamily I O U) :
    Cut.capacity (encodedForcedCutEdges es I O)
      ((contractEnumeration I O).encodeShore (descendShore I O U)) = Cut.capacity es U := by
  rw [encodedForcedCutEdges,VertexEnumeration.encoded_cut_value,forced_cut_lift_value,
    lift_descend_shore I O U hU.1 hU.2]

theorem contracted_source_sink_distinct {n : Nat} (I O : List (Fin n)) :
    (contractEnumeration I O).encode .source ≠ (contractEnumeration I O).encode .sink := by
  intro he
  have h := (contractEnumeration I O).encode_injective he
  cases h

theorem least_cut_gives_forced_minimum {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) (hd : ForcedDisjoint I O)
    (X : Shore (contractEnumeration I O).vertices.length)
    (hX : Flow.LeastMinimumSourceCut (Cut.directedImage (encodedForcedCutEdges es I O))
      ((contractEnumeration I O).encode .source) ((contractEnumeration I O).encode .sink) X) :
    GR.LeastMinimizer (GR.ForcedFamily I O) (GR.cutObjective es)
      (liftShore I O ((contractEnumeration I O).decodeShore X)) := by
  let E := contractEnumeration I O
  let U := liftShore I O (E.decodeShore X)
  have hsource : ContractSourceShore (E.decodeShore X) := ⟨hX.1.1,hX.1.2.1⟩
  have hU : GR.ForcedFamily I O U :=
    ⟨lift_forced_inside I O _ hsource,lift_forced_outside I O hd _ hsource⟩
  have hmin : ∀ W, GR.ForcedFamily I O W → GR.cutObjective es U ≤ GR.cutObjective es W := by
    intro W hW
    have hwsrc : E.encodeShore (descendShore I O W) (E.encode .source) = true := by
      simp [VertexEnumeration.encodeShore,VertexEnumeration.decode_encode,descendShore]
    have hwsink : E.encodeShore (descendShore I O W) (E.encode .sink) = false := by
      simp [VertexEnumeration.encodeShore,VertexEnumeration.decode_encode,descendShore]
    have hm := hX.1.2.2 (E.encodeShore (descendShore I O W)) hwsrc hwsink
    rw [Cut.directed_image_cut,Cut.directed_image_cut,
      encoded_forced_cut_lift_value,forced_cut_descend_value es I O W hW] at hm
    exact Int.ofNat_le.mpr hm
  refine ⟨hU,hmin,?_⟩
  intro W hW heq v hv
  let Y := E.encodeShore (descendShore I O W)
  have hySource : Y (E.encode .source) = true := by
    simp [Y,VertexEnumeration.encodeShore,VertexEnumeration.decode_encode,descendShore]
  have hySink : Y (E.encode .sink) = false := by
    simp [Y,VertexEnumeration.encodeShore,VertexEnumeration.decode_encode,descendShore]
  have heq' : Cut.capacity (encodedForcedCutEdges es I O) Y =
      Cut.capacity (encodedForcedCutEdges es I O) X := by
    rw [encoded_forced_cut_lift_value,show Y = E.encodeShore (descendShore I O W) from rfl,
      VertexEnumeration.decode_encode_shore,lift_descend_shore I O W hW.1 hW.2,
      encoded_forced_cut_lift_value]
    exact Int.ofNat_inj.mp heq
  have hyMin : Flow.MinimumSourceCut (Cut.directedImage (encodedForcedCutEdges es I O))
      (E.encode .source) (E.encode .sink) Y := by
    refine ⟨hySource,hySink,?_⟩
    intro Z hzsrc hzsink
    have hm := hX.1.2.2 Z hzsrc hzsink
    simpa only [Cut.directed_image_cut,heq'] using hm
  have hinside := hX.2 Y hyMin (E.encode (contractRoutedVertex I O (.original v))) hv
  change liftShore I O (E.decodeShore (E.encodeShore (descendShore I O W))) v = true at hinside
  rw [VertexEnumeration.decode_encode_shore,lift_descend_shore I O W hW.1 hW.2] at hinside
  exact hinside

theorem forced_family_nonempty_iff {n : Nat} (I O : List (Fin n)) :
    (∃ U, GR.ForcedFamily I O U) ↔ ForcedDisjoint I O := by
  constructor
  · rintro ⟨U,hi,ho⟩ v hvi hvo
    have := hi v hvi
    have := ho v hvo
    grind
  · intro hd
    refine ⟨listShore I,?_,?_⟩
    · intro v hv
      simp [listShore,hv]
    · intro v hv
      have hi : v ∉ I := fun h => hd v h hv
      simp [listShore,hi]

/-- Existence of the least ordinary constrained cut follows from the proved
flow theorem, with no optimal-cut premise. -/
theorem forced_least_minimum_exists {n : Nat} (es : List (Cut.Edge (Fin n)))
    (I O : List (Fin n)) (hd : ForcedDisjoint I O) :
    ∃ U, GR.LeastMinimizer (GR.ForcedFamily I O) (GR.cutObjective es) U := by
  obtain ⟨entries,_,_,hc,_⟩ := Flow.least_minimum_cut_exists
    (Cut.directedImage (encodedForcedCutEdges es I O))
    ((contractEnumeration I O).encode .source) ((contractEnumeration I O).encode .sink)
    (contracted_source_sink_distinct I O)
  exact ⟨_,least_cut_gives_forced_minimum es I O hd (Flow.residualSearch entries _) hc⟩

end Paper2
