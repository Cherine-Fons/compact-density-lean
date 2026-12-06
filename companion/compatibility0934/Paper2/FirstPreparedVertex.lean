import Paper2.FirstIndexGeneral

/-! Relate the ordered scan on a prepared graph to the original input labels. -/
set_option autoImplicit false

namespace Paper2.FirstIndexDegree
open Paper2

/-- The decoded winner is the earliest surviving input vertex attaining the
maximum prepared ratio. Clipping is reflected in the score in the conclusion. -/
theorem prepared_winner_in_input_order {n : Nat} (G : CompactInstance n)
    (u : Fin n) (hu : 0 < vertexDegree G.support u)
    (he : u < trimDecode G.support (FirstIndex.vertex (clippedTrimmedInstance G))) :
    vertexDegreeRatio (clippedTrimmedInstance G) (trimEncode G.support u hu) <
      vertexDegreeRatio (clippedTrimmedInstance G) (FirstIndex.vertex (clippedTrimmedInstance G)) := by
  let v := FirstIndex.vertex (clippedTrimmedInstance G)
  have hv := trim_decode_positive G.support v
  have hlt := trim_encode_strict G.support u (trimDecode G.support v) hu hv he
  rw [trim_encode_decode] at hlt
  rw [FirstIndex.vertex_ratio]
  exact winner_strict_prefix _ _ (degree_vector_correct _) _ hlt

end Paper2.FirstIndexDegree
