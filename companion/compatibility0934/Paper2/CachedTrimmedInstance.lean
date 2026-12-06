import Paper2.TrimCache

/-!
Typed compact output reconstructed from materialized rank and capacity arrays.
The equality to the semantic clipped/isolate-deleted instance is a theorem;
the executable constructors do not call idxOf or recompute graph degrees.
-/

namespace Paper2

structure ValidTrimCache {n : Nat} (G : CompactInstance n) (d : TrimCacheData n) : Prop where
  count : d.count=trimCount G.support
  rank : ∀ v (hv : 0 < vertexDegree G.support v),
    degreeRead d.ranks v=(trimEncode G.support v hv).val
  capacity : ∀ i : Fin (trimCount G.support),
    d.capacities[i.val]'(Nat.lt_of_lt_of_le i.isLt (trim_count_le G.support))=
      clipCapacity G.support G.capacity (trimDecode G.support i)
  decode : ∀ i : Fin (trimCount G.support),
    d.decode[i.val]'(Nat.lt_of_lt_of_le i.isLt (trim_count_le G.support))=
      (trimDecode G.support i).val

theorem trim_cache_valid {n : Nat} (G : CompactInstance n) : ValidTrimCache G (trimCacheData G) :=
  ⟨trim_cache_count G,trim_cache_rank G,trim_cache_capacity G,trim_cache_decode G⟩

def cachedTrimEdge {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) (e : SupportEdge n) (he : e ∈ G.support) :
    SupportEdge (trimCount G.support) where
  u := ⟨degreeRead d.ranks e.u,by
    rw [hd.rank e.u (edge_endpoint_degree_positive G.support e he e.u (Or.inl rfl))]
    exact (trimEncode G.support e.u _).isLt⟩
  v := ⟨degreeRead d.ranks e.v,by
    rw [hd.rank e.v (edge_endpoint_degree_positive G.support e he e.v (Or.inr rfl))]
    exact (trimEncode G.support e.v _).isLt⟩
  oriented := by
    change degreeRead d.ranks e.u < degreeRead d.ranks e.v
    rw [hd.rank e.u (edge_endpoint_degree_positive G.support e he e.u (Or.inl rfl)),
      hd.rank e.v (edge_endpoint_degree_positive G.support e he e.v (Or.inr rfl))]
    exact trim_encode_strict G.support e.u e.v _ _ e.oriented
  multiplicity := e.multiplicity
  multiplicity_pos := e.multiplicity_pos

theorem cached_trim_edge_refines {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) (e : SupportEdge n) (he : e ∈ G.support) :
    cachedTrimEdge G d hd e he=trimEdge G.support e he := by
  have hu : (cachedTrimEdge G d hd e he).u=(trimEdge G.support e he).u :=
    Fin.ext (hd.rank e.u (edge_endpoint_degree_positive G.support e he e.u (Or.inl rfl)))
  have hv : (cachedTrimEdge G d hd e he).v=(trimEdge G.support e he).v :=
    Fin.ext (hd.rank e.v (edge_endpoint_degree_positive G.support e he e.v (Or.inr rfl)))
  cases heq : cachedTrimEdge G d hd e he with
  | mk u v ho q hq =>
    cases heq' : trimEdge G.support e he with
    | mk u' v' ho' q' hq' =>
      simp only [heq,heq'] at hu hv
      cases hu; cases hv
      have hqeq : q=q' := by
        have h1 := congrArg SupportEdge.multiplicity heq
        have h2 := congrArg SupportEdge.multiplicity heq'
        exact h1.symm.trans h2
      cases hqeq
      rfl

def cachedTrimSupport {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) : List (SupportEdge (trimCount G.support)) :=
  G.support.attach.map (fun e => cachedTrimEdge G d hd e.val e.property)

theorem cached_trim_support_refines {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) : cachedTrimSupport G d hd=trimSupport G.support := by
  simp [cachedTrimSupport,trimSupport,cached_trim_edge_refines]

def cachedTrimmedGraph {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) : CompactInstance (trimCount G.support) where
  support := cachedTrimSupport G d hd
  support_nonempty := by
    rw [cached_trim_support_refines]
    exact (clippedTrimmedInstance G).support_nonempty
  support_simple := by
    rw [cached_trim_support_refines]
    exact trim_support_simple G.support G.support_simple
  capacity := fun i => d.capacities[i.val]'(Nat.lt_of_lt_of_le i.isLt (trim_count_le G.support))
  capacity_pos := fun i => by
    rw [hd.capacity]
    exact (clippedTrimmedInstance G).capacity_pos i

theorem cached_trimmed_graph_refines {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) : cachedTrimmedGraph G d hd=clippedTrimmedInstance G := by
  have hs := cached_trim_support_refines G d hd
  have hc : (fun i : Fin (trimCount G.support) =>
      d.capacities[i.val]'(Nat.lt_of_lt_of_le i.isLt (trim_count_le G.support))) =
      fun i => clipCapacity G.support G.capacity (trimDecode G.support i) :=
    funext hd.capacity
  simp only [cachedTrimmedGraph,clippedTrimmedInstance,hs,hc]

/-- The count stored in the output is the counter computed by the cached
filter. The type cast changes only dependent type information. -/
private theorem active_cast {a b : Nat} (h : a=b) (H : CompactInstance a) (ha : Active H) :
    Active (cast (congrArg CompactInstance h) H) := by
  cases h
  exact ha

private theorem active_input_cast_eq {a b : Nat} (h : a=b) (H : CompactInstance a) (ha : Active H) :
    (⟨b,cast (congrArg CompactInstance h) H,active_cast h H ha⟩ : ActiveCapacityInput) =
      ⟨a,H,ha⟩ := by
  cases h
  rfl

private theorem active_input_eq {a : Nat} (H K : CompactInstance a)
    (ha : Active H) (hk : Active K) (h : H=K) :
    (⟨a,H,ha⟩ : ActiveCapacityInput)=⟨a,K,hk⟩ := by
  cases h
  rfl

def cachedActiveCapacityInput {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) : ActiveCapacityInput where
  vertexCount := d.count
  graph := cast (congrArg CompactInstance hd.count.symm) (cachedTrimmedGraph G d hd)
  active := by
    apply active_cast hd.count.symm
    rw [cached_trimmed_graph_refines]
    exact clipped_trimmed_active G

theorem cached_active_capacity_input_refines {n : Nat} (G : CompactInstance n)
    (d : TrimCacheData n) (hd : ValidTrimCache G d) :
    cachedActiveCapacityInput G d hd =
      ⟨trimCount G.support,clippedTrimmedInstance G,clipped_trimmed_active G⟩ := by
  have ha : Active (cachedTrimmedGraph G d hd) := by
    rw [cached_trimmed_graph_refines]
    exact clipped_trimmed_active G
  change (⟨d.count,cast (congrArg CompactInstance hd.count.symm) (cachedTrimmedGraph G d hd),
    active_cast hd.count.symm _ ha⟩ : ActiveCapacityInput)=_
  rw [active_input_cast_eq hd.count.symm (cachedTrimmedGraph G d hd) ha]
  exact active_input_eq _ _ _ _ (cached_trimmed_graph_refines G d hd)

/-- The counted support pass supplies its already materialized output here;
rebuilding the graph does not repeat that pass. -/
def cachedGraphFromSupport {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) (es : List (SupportEdge (trimCount G.support)))
    (hes : es=cachedTrimSupport G d hd) : CompactInstance (trimCount G.support) where
  support := es
  support_nonempty := by rw [hes]; exact (cachedTrimmedGraph G d hd).support_nonempty
  support_simple := by rw [hes]; exact (cachedTrimmedGraph G d hd).support_simple
  capacity := fun i => d.capacities[i.val]'(Nat.lt_of_lt_of_le i.isLt (trim_count_le G.support))
  capacity_pos := (cachedTrimmedGraph G d hd).capacity_pos

theorem cached_graph_from_support_refines {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) (es : List (SupportEdge (trimCount G.support)))
    (hes : es=cachedTrimSupport G d hd) :
    cachedGraphFromSupport G d hd es hes=clippedTrimmedInstance G := by
  have h : cachedGraphFromSupport G d hd es hes=cachedTrimmedGraph G d hd := by
    simp only [cachedGraphFromSupport,cachedTrimmedGraph,hes]
  exact h.trans (cached_trimmed_graph_refines G d hd)

def cachedActiveFromSupport {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) (es : List (SupportEdge (trimCount G.support)))
    (hes : es=cachedTrimSupport G d hd) : ActiveCapacityInput where
  vertexCount := d.count
  graph := cast (congrArg CompactInstance hd.count.symm) (cachedGraphFromSupport G d hd es hes)
  active := by
    apply active_cast hd.count.symm
    rw [cached_graph_from_support_refines]
    exact clipped_trimmed_active G

theorem cached_active_from_support_refines {n : Nat} (G : CompactInstance n)
    (d : TrimCacheData n) (hd : ValidTrimCache G d)
    (es : List (SupportEdge (trimCount G.support))) (hes : es=cachedTrimSupport G d hd) :
    cachedActiveFromSupport G d hd es hes =
      ⟨trimCount G.support,clippedTrimmedInstance G,clipped_trimmed_active G⟩ := by
  have ha : Active (cachedGraphFromSupport G d hd es hes) := by
    rw [cached_graph_from_support_refines]
    exact clipped_trimmed_active G
  change (⟨d.count,cast (congrArg CompactInstance hd.count.symm) (cachedGraphFromSupport G d hd es hes),
    active_cast hd.count.symm _ ha⟩ : ActiveCapacityInput)=_
  rw [active_input_cast_eq hd.count.symm (cachedGraphFromSupport G d hd es hes) ha]
  exact active_input_eq _ _ _ _ (cached_graph_from_support_refines G d hd es hes)

end Paper2
