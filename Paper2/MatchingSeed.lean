import Paper2.UnitWitnessCost
import Paper2.IsolateRemoval

/-! Ordered matching-edge initialization for the residual case of the empty-family and unit-witness lemmas. -/

namespace Paper2.MatchingSeed

/-- Select the smaller endpoint of each of the first two records in the supplied support order. -/
def shore {n : Nat} (a b : SupportEdge n) : Shore n :=
  fun w => decide (w = a.u ∨ w = b.u)

private theorem degree_cons {n : Nat} (e : SupportEdge n) (es : List (SupportEdge n)) (w : Fin n) :
    vertexDegree (e :: es) w = (if e.u = w ∨ e.v = w then e.multiplicity else 0) + vertexDegree es w := rfl

private theorem unit_head {n : Nat} (e : SupportEdge n) (es : List (SupportEdge n)) (w : Fin n)
    (h : vertexDegree (e :: es) w = 1) (hw : e.u = w ∨ e.v = w) :
    e.multiplicity = 1 ∧ vertexDegree es w = 0 := by
  rw [degree_cons, ite_eq_left hw] at h
  have hp := e.multiplicity_pos
  omega

/-- Unit degrees force at least two support records whenever there are at least two copies. -/
theorem first_two_exist {n : Nat} (G : CompactInstance n)
    (hd : ∀ w, vertexDegree G.support w = 1) (hq : 2 ≤ totalMultiplicity G.support) :
    ∃ a b es, G.support = a :: b :: es := by
  cases he : G.support with
  | nil => exact False.elim (G.support_nonempty he)
  | cons a es =>
    cases es with
    | nil =>
      have hh := hd a.u
      rw [he] at hh hq
      have ha := (unit_head a [] a.u hh (Or.inl rfl)).1
      simp [totalMultiplicity, ha] at hq
    | cons b es => exact ⟨a, b, es, rfl⟩

/-- The selected shore has exactly the indicated boundary records and two unit coordinates. -/
theorem first_two_boundary {n : Nat} (a b : SupportEdge n) (es : List (SupportEdge n))
    (hd : ∀ w, vertexDegree (a :: b :: es) w = 1) :
    a.u ≠ b.u ∧ a.multiplicity = 1 ∧ b.multiplicity = 1 ∧
      boundaryEdges (a :: b :: es) (shore a b) = [a,b] := by
  have hau := unit_head a (b :: es) a.u (hd a.u) (Or.inl rfl)
  have hav := unit_head a (b :: es) a.v (hd a.v) (Or.inr rfl)
  have hdisj (w : Fin n) (hz : vertexDegree (b :: es) w = 0) : ¬(b.u = w ∨ b.v = w) := by
    intro h
    have hp := edge_endpoint_degree_positive (b :: es) b (by simp) w h
    omega
  have hbu := hdisj a.u hau.2
  have hbv := hdisj a.v hav.2
  have hne : a.u ≠ b.u := fun h => hbu (Or.inl h.symm)
  have havbu : a.v ≠ b.u := fun h => hbv (Or.inl h.symm)
  have hbd := hd b.u
  rw [degree_cons, ite_eq_right (show ¬(a.u = b.u ∨ a.v = b.u) by simp [hne, havbu]), Nat.zero_add] at hbd
  have hbu' := unit_head b es b.u hbd (Or.inl rfl)
  have htailA := hau.2
  rw [degree_cons, ite_eq_right hbu, Nat.zero_add] at htailA
  have hboundary : es.filter (edgeCrosses (shore a b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have hm (x : Fin n) (hz : vertexDegree es x = 0) : ¬(e.u = x ∨ e.v = x) := by
      intro hx
      have hp := edge_endpoint_degree_positive es e he x hx
      omega
    have ha := hm a.u htailA
    have hb := hm b.u hbu'.2
    simp only [not_or] at ha hb
    simp [edgeCrosses, shore, ha.1, ha.2, hb.1, hb.2]
  have havau := Ne.symm (supportEdge_ne a)
  have hbvbu := Ne.symm (supportEdge_ne b)
  have hbvau : b.v ≠ a.u := fun h => hbu (Or.inr h)
  have hca : edgeCrosses (shore a b) a = true := by simp [edgeCrosses, shore, havau, havbu]
  have hcb : edgeCrosses (shore a b) b = true := by simp [edgeCrosses, shore, hbvau, hbvbu]
  exact ⟨hne, hau.1, hbu'.1, by simp [boundaryEdges, hca, hcb, hboundary]⟩

private theorem selected_perm {n : Nat} (a b : SupportEdge n) (hne : a.u ≠ b.u) :
    (selectedVertices (shore a b)).Perm [a.u,b.u] := by
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (List.nodup_finRange n))
    (by simp [hne])).mpr
  intro w
  simp [shore]

/-- Both proof steps are explicit. Selecting the first crossing copy gives `[1,0]` in the
empty-family proof; the unit-witness parity step omits the first copy and gives `[0,1]`. -/
theorem first_two_witness {n : Nat} (G : CompactInstance n) (a b : SupportEdge n)
    (es : List (SupportEdge n)) (he : G.support = a :: b :: es)
    (hf : ∀ w, G.capacity w = 1) (hd : ∀ w, vertexDegree G.support w = 1) :
    CompactAdmissible G (shore a b) [1,0] ∧ unitBoundaryCounts G (shore a b) = [0,1] ∧
      CompactAdmissible G (shore a b) [0,1] ∧ compactPairDensity G (shore a b) [0,1] = 1 := by
  obtain ⟨hne, ha, hb, hbound⟩ := first_two_boundary a b es (he ▸ hd)
  have hp := selected_perm a b hne
  have hs : shoreCapacity G (shore a b) = 2 := by
    unfold shoreCapacity
    rw [(hp.map G.capacity).sum_nat]
    simp [hf]
  have hd' : shoreDegreeSum G.support (shore a b) = 2 := by
    unfold shoreDegreeSum
    rw [(hp.map (vertexDegree G.support)).sum_nat]
    simp [hd]
  have hc : graphIntegerCapacities G.support (shore a b) = [1,1] := by
    simp [graphIntegerCapacities, boundaryCapacities, he, hbound, ha, hb]
  have hz := sum_graph_integer_capacities G.support (shore a b)
  rw [hc] at hz
  have hbd : boundaryMultiplicity G.support (shore a b) = 2 := by simp at hz; omega
  have hdeg := shore_degree_identity G.support (shore a b)
  have hi : internalMultiplicity G.support (shore a b) = 0 := by omega
  have hnon : shoreNonempty (shore a b) := ⟨a.u, by simp [shore]⟩
  refine ⟨⟨hnon, ?_⟩, ?_, ⟨hnon, ?_⟩, ?_⟩
  · unfold FixedShoreSelection GraphIntegerBoundaryCounts
    rw [hs, hc]
    exact ⟨.cons (by decide) (by decide) (.cons (by decide) (by decide) .nil), by decide⟩
  · simp [unitBoundaryCounts, hs, hbd, hc, omitFirstCopy]
  · unfold FixedShoreSelection GraphIntegerBoundaryCounts
    rw [hs, hc]
    exact ⟨.cons (by decide) (by decide) (.cons (by decide) (by decide) .nil), by decide⟩
  · unfold compactPairDensity boundaryVectorDensity
    rw [hs, hi]
    decide

end Paper2.MatchingSeed
