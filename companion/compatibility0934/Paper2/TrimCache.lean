import Paper2.ClippedIndexEquivalence

/-!
Concrete indexed tables for deleting isolates. Survivors are selected using an
already constructed degree vector. The rank table converts old endpoints to
their positions in the surviving order. A sequential value pass materializes
new capacities and the inverse vertex map. These passes never expand copies.
-/

namespace Paper2

def cachedSurvivors {n : Nat} (degrees : Vector Nat n) : List (Fin n) → Nat × List (Fin n)
  | [] => (0,[])
  | v::vs =>
      let r := cachedSurvivors degrees vs
      if 0 < degreeRead degrees v then (r.1+1,v::r.2) else r

theorem cached_survivors_list {n : Nat} (degrees : Vector Nat n) (vs : List (Fin n)) :
    (cachedSurvivors degrees vs).2 = vs.filter (fun v => decide (0 < degreeRead degrees v)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [cachedSurvivors,ih]; split <;> simp_all

theorem cached_survivors_count {n : Nat} (degrees : Vector Nat n) (vs : List (Fin n)) :
    (cachedSurvivors degrees vs).1 = (cachedSurvivors degrees vs).2.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [cachedSurvivors]; split <;> simp_all

theorem cached_survivors_correct {n : Nat} (G : CompactInstance n) :
    (cachedSurvivors (degreeVector G) (List.finRange n)).2=nonisolatedVertices G.support := by
  rw [cached_survivors_list]
  simp [nonisolatedVertices,degree_vector_correct]

theorem cached_survivors_count_correct {n : Nat} (G : CompactInstance n) :
    (cachedSurvivors (degreeVector G) (List.finRange n)).1=trimCount G.support := by
  rw [cached_survivors_count,cached_survivors_correct]
  rfl

def assignVertexRanks {n : Nat} : List (Fin n) → Nat → Vector Nat n → Vector Nat n
  | [],_,table => table
  | v::vs,k,table => assignVertexRanks vs (k+1) (table.set v.val k)

theorem assigned_rank_unlisted {n : Nat} (vs : List (Fin n)) (k : Nat)
    (table : Vector Nat n) (v : Fin n) (h : v ∉ vs) :
    degreeRead (assignVertexRanks vs k table) v=degreeRead table v := by
  induction vs generalizing k table with
  | nil => rfl
  | cons u vs ih =>
    have hne : u.val ≠ v.val := by
      intro he
      exact h (List.mem_cons.mpr (Or.inl (Fin.ext he.symm)))
    rw [assignVertexRanks,ih (table := table.set u.val k) (k := k+1)
      (fun hv => h (List.mem_cons.mpr (Or.inr hv)))]
    simp [degreeRead,Vector.getElem_set_ne,hne]

theorem assigned_rank_listed {n : Nat} (vs : List (Fin n)) (hnd : vs.Nodup) (k : Nat)
    (table : Vector Nat n) (v : Fin n) (hv : v ∈ vs) :
    degreeRead (assignVertexRanks vs k table) v=k+vs.idxOf v := by
  induction vs generalizing k table with
  | nil => simp at hv
  | cons u vs ih =>
    have hn := List.nodup_cons.mp hnd
    by_cases he : v=u
    · subst v
      rw [assignVertexRanks,assigned_rank_unlisted vs (k+1) _ u hn.1]
      simp [degreeRead]
    · have ht : v ∈ vs := by simpa [he] using hv
      rw [assignVertexRanks,ih hn.2 (k+1) (table.set u.val k) ht]
      simp [List.idxOf_cons,Ne.symm he]
      omega

/-- Write values into consecutive new-vertex cells of a fixed-size indexed
array. Bounds checks are retained in the executable operation; below, all
actual writes are proved in range. -/
def assignSequentialValues {n : Nat} (value : Fin n → Nat) :
    List (Fin n) → Nat → Vector Nat n → Vector Nat n
  | [],_,table => table
  | v::vs,k,table => assignSequentialValues value vs (k+1) (table.setIfInBounds k (value v))

theorem sequential_values_before {n : Nat} (value : Fin n → Nat) (vs : List (Fin n))
    (k : Nat) (table : Vector Nat n) (i : Nat) (hi : i < n) (hik : i < k) :
    (assignSequentialValues value vs k table)[i]=table[i] := by
  induction vs generalizing k table with
  | nil => rfl
  | cons v vs ih =>
    rw [assignSequentialValues,ih (k+1) _ (by omega)]
    simp [show k≠i by omega]

theorem sequential_values_at {n : Nat} (value : Fin n → Nat) (vs : List (Fin n))
    (k : Nat) (table : Vector Nat n) (hbound : k+vs.length ≤ n)
    (j : Nat) (hj : j < vs.length) :
    (assignSequentialValues value vs k table)[k+j]'(by omega)=value vs[j] := by
  induction vs generalizing k table j with
  | nil => simp at hj
  | cons v vs ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero,List.getElem_cons_zero]
      rw [assignSequentialValues,sequential_values_before value vs (k+1) _ k
        (by simp only [List.length_cons] at hbound; omega) (by omega)]
      simp
    | succ j =>
      have hj' : j < vs.length := by simpa using hj
      have hb' : (k+1)+vs.length≤n := by simp only [List.length_cons] at hbound; omega
      have h := ih (k+1) (table.setIfInBounds k (value v)) hb' j hj'
      have he : k+(j+1)=(k+1)+j := by omega
      simpa only [assignSequentialValues,List.getElem_cons_succ,he] using h

structure TrimCacheData (n : Nat) where
  count : Nat
  ranks : Vector Nat n
  capacities : Vector Nat n
  decode : Vector Nat n

def trimCacheData {n : Nat} (G : CompactInstance n) : TrimCacheData n :=
  let degrees := degreeVector G
  let survivors := cachedSurvivors degrees (List.finRange n)
  let ranks := assignVertexRanks survivors.2 0 (Vector.replicate n 0)
  let capacities := assignSequentialValues (fun v => min (G.capacity v) (degreeRead degrees v))
    survivors.2 0 (Vector.replicate n 0)
  let decode := assignSequentialValues Fin.val survivors.2 0 (Vector.replicate n 0)
  ⟨survivors.1,ranks,capacities,decode⟩

theorem trim_cache_count {n : Nat} (G : CompactInstance n) :
    (trimCacheData G).count=trimCount G.support := cached_survivors_count_correct G

theorem trim_cache_rank {n : Nat} (G : CompactInstance n) (v : Fin n)
    (hv : 0 < vertexDegree G.support v) :
    degreeRead (trimCacheData G).ranks v=(trimEncode G.support v hv).val := by
  change degreeRead (assignVertexRanks _ 0 _) v=_
  rw [cached_survivors_correct,assigned_rank_listed _ (nonisolated_vertices_nodup G.support)
    0 _ v ((mem_nonisolated_vertices G.support v).mpr hv)]
  simp [trimEncode]

theorem trim_cache_capacity {n : Nat} (G : CompactInstance n) (i : Fin (trimCount G.support)) :
    (trimCacheData G).capacities[i.val]'(Nat.lt_of_lt_of_le i.isLt (trim_count_le G.support))=
      clipCapacity G.support G.capacity (trimDecode G.support i) := by
  have hi : i.val < n := Nat.lt_of_lt_of_le i.isLt (trim_count_le G.support)
  change (assignSequentialValues _ _ 0 _)[i.val]=_
  rw [cached_survivors_correct]
  have h := sequential_values_at (fun v => min (G.capacity v) (degreeRead (degreeVector G) v))
    (nonisolatedVertices G.support) 0 (Vector.replicate n 0)
    (by simpa [trimCount] using trim_count_le G.support) i.val i.isLt
  simpa [degree_vector_correct,clipCapacity,trimDecode] using h

theorem trim_cache_decode {n : Nat} (G : CompactInstance n) (i : Fin (trimCount G.support)) :
    (trimCacheData G).decode[i.val]'(Nat.lt_of_lt_of_le i.isLt (trim_count_le G.support))=
      (trimDecode G.support i).val := by
  have hi : i.val < n := Nat.lt_of_lt_of_le i.isLt (trim_count_le G.support)
  change (assignSequentialValues _ _ 0 _)[i.val]=_
  rw [cached_survivors_correct]
  have h := sequential_values_at Fin.val (nonisolatedVertices G.support) 0 (Vector.replicate n 0)
    (by simpa [trimCount] using trim_count_le G.support) i.val i.isLt
  simpa [trimDecode] using h

end Paper2
