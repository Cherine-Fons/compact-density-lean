import Paper2.CapacityClipping
import Init.Data.List.Nat.Pairwise

/-!
Actual finite reindexing after isolated vertices are deleted. The support order
and every multiplicity are retained. The semantic encoder uses the position in
the sorted surviving-vertex list; a separate counted implementation may cache
those positions without changing this construction.
-/

namespace Paper2

def nonisolatedVertices {n : Nat} (es : List (SupportEdge n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (0 < vertexDegree es v))

theorem mem_nonisolated_vertices {n : Nat} (es : List (SupportEdge n)) (v : Fin n) :
    v ∈ nonisolatedVertices es ↔ 0 < vertexDegree es v := by
  simp [nonisolatedVertices,List.mem_finRange]

theorem nonisolated_vertices_nodup {n : Nat} (es : List (SupportEdge n)) :
    (nonisolatedVertices es).Nodup := (List.nodup_finRange n).filter _

theorem nonisolated_vertices_ordered {n : Nat} (es : List (SupportEdge n)) :
    (nonisolatedVertices es).Pairwise (fun u v => u < v) :=
  (List.pairwise_lt_finRange n).filter _

def trimCount {n : Nat} (es : List (SupportEdge n)) : Nat := (nonisolatedVertices es).length

theorem trim_count_le {n : Nat} (es : List (SupportEdge n)) : trimCount es ≤ n := by
  have h := List.length_filter_le (fun v => decide (0 < vertexDegree es v)) (List.finRange n)
  simpa [trimCount,nonisolatedVertices] using h

def trimDecode {n : Nat} (es : List (SupportEdge n)) (i : Fin (trimCount es)) : Fin n :=
  (nonisolatedVertices es)[i.val]'i.isLt

theorem trim_decode_positive {n : Nat} (es : List (SupportEdge n)) (i : Fin (trimCount es)) :
    0 < vertexDegree es (trimDecode es i) :=
  (mem_nonisolated_vertices es _).mp (List.getElem_mem i.isLt)

def trimEncode {n : Nat} (es : List (SupportEdge n)) (v : Fin n)
    (hv : 0 < vertexDegree es v) : Fin (trimCount es) :=
  ⟨(nonisolatedVertices es).idxOf v,
    List.idxOf_lt_length_of_mem ((mem_nonisolated_vertices es v).mpr hv)⟩

theorem trim_decode_encode {n : Nat} (es : List (SupportEdge n)) (v : Fin n)
    (hv : 0 < vertexDegree es v) : trimDecode es (trimEncode es v hv) = v :=
  List.getElem_idxOf _

theorem trim_decode_injective {n : Nat} (es : List (SupportEdge n)) :
    Function.Injective (trimDecode es) := by
  intro i j h
  apply Fin.ext
  exact (nonisolated_vertices_nodup es).getElem_inj.mp h

theorem trim_encode_decode {n : Nat} (es : List (SupportEdge n)) (i : Fin (trimCount es)) :
    trimEncode es (trimDecode es i) (trim_decode_positive es i) = i := by
  apply trim_decode_injective es
  exact trim_decode_encode es _ _

theorem trim_encode_eq_iff {n : Nat} (es : List (SupportEdge n)) (v : Fin n)
    (hv : 0 < vertexDegree es v) (i : Fin (trimCount es)) :
    trimEncode es v hv = i ↔ v = trimDecode es i := by
  constructor
  · intro h
    rw [← trim_decode_encode es v hv,h]
  · intro h
    apply trim_decode_injective es
    rw [trim_decode_encode,h]

theorem trim_encode_strict {n : Nat} (es : List (SupportEdge n)) (u v : Fin n)
    (hu : 0 < vertexDegree es u) (hv : 0 < vertexDegree es v) (huv : u.val < v.val) :
    (trimEncode es u hu).val < (trimEncode es v hv).val := by
  by_cases ht : (trimEncode es u hu).val < (trimEncode es v hv).val
  · exact ht
  have hle : (trimEncode es v hv).val ≤ (trimEncode es u hu).val := by omega
  by_cases he : (trimEncode es v hv).val = (trimEncode es u hu).val
  · have hi : trimEncode es v hv = trimEncode es u hu := Fin.ext he
    have hd := congrArg (trimDecode es) hi
    rw [trim_decode_encode,trim_decode_encode] at hd
    have := congrArg Fin.val hd
    omega
  · have hlt : (trimEncode es v hv).val < (trimEncode es u hu).val := by omega
    have hrel := (nonisolated_vertices_ordered es).rel_getElem_of_lt
      (trimEncode es v hv).isLt (trimEncode es u hu).isLt hlt
    change trimDecode es (trimEncode es v hv) < trimDecode es (trimEncode es u hu) at hrel
    rw [trim_decode_encode,trim_decode_encode] at hrel
    change v.val < u.val at hrel
    omega

theorem edge_endpoint_degree_positive {n : Nat} (es : List (SupportEdge n))
    (e : SupportEdge n) (he : e ∈ es) (v : Fin n) (hv : e.u=v ∨ e.v=v) :
    0 < vertexDegree es v := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | he
    · have hp := e.multiplicity_pos
      simp only [vertexDegree,List.map_cons,List.sum_cons,ite_eq_left hv]
      omega
    · have ht := ih he
      simp only [vertexDegree,List.map_cons,List.sum_cons]
      change 0 < (if a.u=v ∨ a.v=v then a.multiplicity else 0)+vertexDegree es v
      omega

def trimEdge {n : Nat} (es : List (SupportEdge n)) (e : SupportEdge n) (he : e ∈ es) :
    SupportEdge (trimCount es) where
  u := trimEncode es e.u (edge_endpoint_degree_positive es e he e.u (Or.inl rfl))
  v := trimEncode es e.v (edge_endpoint_degree_positive es e he e.v (Or.inr rfl))
  oriented := trim_encode_strict es e.u e.v _ _ e.oriented
  multiplicity := e.multiplicity
  multiplicity_pos := e.multiplicity_pos

def trimSupport {n : Nat} (es : List (SupportEdge n)) : List (SupportEdge (trimCount es)) :=
  es.attach.map (fun e => trimEdge es e.val e.property)

theorem trim_support_length {n : Nat} (es : List (SupportEdge n)) :
    (trimSupport es).length = es.length := by simp [trimSupport]

theorem trim_support_multiplicities {n : Nat} (es : List (SupportEdge n)) :
    (trimSupport es).map SupportEdge.multiplicity = es.map SupportEdge.multiplicity := by
  simp [trimSupport,trimEdge,List.map_map]

theorem trim_support_decoded_endpoints {n : Nat} (es : List (SupportEdge n)) :
    (trimSupport es).map (fun e => (trimDecode es e.u,trimDecode es e.v)) =
      es.map (fun e => (e.u,e.v)) := by
  simp [trimSupport,trimEdge,List.map_map,trim_decode_encode]

theorem trim_support_simple {n : Nat} (es : List (SupportEdge n))
    (hs : (es.map fun e => (e.u,e.v)).Nodup) :
    ((trimSupport es).map fun e => (e.u,e.v)).Nodup := by
  have hd : (((trimSupport es).map fun e => (e.u,e.v)).map
      (fun p => (trimDecode es p.1,trimDecode es p.2))).Nodup := by
    simpa only [List.map_map,Function.comp_def,trim_support_decoded_endpoints] using hs
  exact List.Pairwise.of_map (fun p => (trimDecode es p.1,trimDecode es p.2))
    (fun a b hne he => hne (congrArg (fun p => (trimDecode es p.1,trimDecode es p.2)) he)) hd

theorem trim_support_degree {n : Nat} (es : List (SupportEdge n)) (i : Fin (trimCount es)) :
    vertexDegree (trimSupport es) i = vertexDegree es (trimDecode es i) := by
  unfold vertexDegree trimSupport
  simp only [List.map_map,Function.comp_def]
  congr 1
  have heq : (fun e : {e // e ∈ es} =>
      if (trimEdge es e.val e.property).u=i ∨ (trimEdge es e.val e.property).v=i
      then (trimEdge es e.val e.property).multiplicity else 0) =
      fun e : {e // e ∈ es} =>
        if e.val.u=trimDecode es i ∨ e.val.v=trimDecode es i then e.val.multiplicity else 0 := by
    funext e
    simp only [trimEdge,trim_encode_eq_iff]
  rw [heq]
  simp

def clippedTrimmedInstance {n : Nat} (G : CompactInstance n) : CompactInstance (trimCount G.support) where
  support := trimSupport G.support
  support_nonempty := by
    intro h
    have hl := congrArg List.length h
    rw [trim_support_length] at hl
    exact G.support_nonempty (List.eq_nil_of_length_eq_zero hl)
  support_simple := trim_support_simple G.support G.support_simple
  capacity := fun i => clipCapacity G.support G.capacity (trimDecode G.support i)
  capacity_pos := fun i => clipped_capacity_positive G.support G.capacity _
    (G.capacity_pos _) (trim_decode_positive G.support i)

theorem clipped_trimmed_active {n : Nat} (G : CompactInstance n) :
    Active (clippedTrimmedInstance G) := by
  intro i
  change clipCapacity G.support G.capacity (trimDecode G.support i) ≤
    vertexDegree (trimSupport G.support) i
  rw [trim_support_degree]
  exact clipped_capacity_le_degree G.support G.capacity _

theorem clipped_trimmed_support_count {n : Nat} (G : CompactInstance n) :
    (clippedTrimmedInstance G).support.length=G.support.length := trim_support_length _

theorem clipped_trimmed_vertex_count {n : Nat} (G : CompactInstance n) :
    trimCount G.support ≤ n := trim_count_le _

end Paper2
