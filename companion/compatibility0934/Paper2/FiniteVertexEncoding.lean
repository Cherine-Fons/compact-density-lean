import Paper2.ParityContraction

/-! A proved finite reindexing interface for the concrete contraction classes. -/
namespace Paper2

structure VertexEnumeration (V : Type) where
  vertices : List V
  complete : ∀ v, v ∈ vertices
  nodup : vertices.Nodup

namespace VertexEnumeration

def encode [DecidableEq V] (E : VertexEnumeration V) (v : V) : Fin E.vertices.length :=
  ⟨E.vertices.idxOf v,List.idxOf_lt_length_of_mem (E.complete v)⟩

def decode (E : VertexEnumeration V) (i : Fin E.vertices.length) : V := E.vertices[i.val]

theorem decode_encode [DecidableEq V] (E : VertexEnumeration V) (v : V) :
    E.decode (E.encode v) = v := List.getElem_idxOf _

theorem encode_decode [DecidableEq V] (E : VertexEnumeration V) (i : Fin E.vertices.length) :
    E.encode (E.decode i) = i := by
  apply Fin.ext
  apply E.nodup.getElem_inj.mp
  exact decode_encode E (decode E i)

theorem encode_injective [DecidableEq V] (E : VertexEnumeration V) :
    Function.Injective E.encode := by
  intro u v h
  have he := congrArg E.decode h
  simpa only [decode_encode] using he

def encodeShore [DecidableEq V] (E : VertexEnumeration V) (U : V → Bool) :
    Fin E.vertices.length → Bool := fun i => U (E.decode i)

def decodeShore [DecidableEq V] (E : VertexEnumeration V)
    (U : Fin E.vertices.length → Bool) : V → Bool := fun v => U (E.encode v)

theorem decode_encode_shore [DecidableEq V] (E : VertexEnumeration V) (U : V → Bool) :
    E.decodeShore (E.encodeShore U) = U := by
  funext v
  simp [decodeShore, encodeShore, decode_encode]

theorem encode_decode_shore [DecidableEq V] (E : VertexEnumeration V)
    (U : Fin E.vertices.length → Bool) : E.encodeShore (E.decodeShore U) = U := by
  funext i
  simp [decodeShore, encodeShore, encode_decode]

theorem encoded_cut_value [DecidableEq V] (E : VertexEnumeration V)
    (es : List (Cut.Edge V)) (U : V → Bool) :
    Cut.capacity (es.map (Cut.mapEdge E.encode)) (E.encodeShore U) = Cut.capacity es U := by
  rw [Cut.capacity_map]
  have h : (fun v => E.encodeShore U (E.encode v)) = U := decode_encode_shore E U
  rw [h]


theorem decoded_vertex_list (E : VertexEnumeration V) :
    (List.finRange E.vertices.length).map E.decode = E.vertices := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [decode]

private theorem filtered_decode_count [DecidableEq V] (E : VertexEnumeration V)
    (is : List (Fin E.vertices.length)) (T U : V → Bool) :
    ((is.filter (E.encodeShore U)).filter (E.encodeShore T)).length =
      (((is.map E.decode).filter U).filter T).length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases hu : U (E.decode i) <;> cases ht : T (E.decode i) <;>
      simp [encodeShore, hu, ht] at * <;> omega

/-- Reindexing preserves the actual terminal intersection cardinality. -/
theorem encoded_terminal_count [DecidableEq V] (E : VertexEnumeration V)
    (T U : V → Bool) :
    terminalCount (E.encodeShore T) (E.encodeShore U) =
      ((E.vertices.filter U).filter T).length := by
  unfold terminalCount selectedVertices
  rw [filtered_decode_count, decoded_vertex_list]

end VertexEnumeration

def contractEnumeration {n : Nat} (I O : List (Fin n)) : VertexEnumeration (ContractVertex I O) :=
  ⟨contractVertices I O,mem_contract_vertices I O,contract_vertices_nodup I O⟩

theorem contract_enumeration_size {n : Nat} (I O : List (Fin n)) :
    (contractEnumeration I O).vertices.length ≤ n+2 := contracted_vertex_count_le I O

end Paper2
