import Paper2.OracleSelectionCost

/-! Counted ordinary forced-cut construction, execution and recovered queries.
The finite class enumeration and both endpoint idxOf scans are explicit. -/

namespace Paper2
namespace OracleRAM

def freeVerticesCounted {n : Nat} (I O : List (Fin n)) :
    List (Fin n) → List (FreeVertex I O) × Nat
  | [] => ([], 1)
  | v :: vs =>
    let rest := freeVerticesCounted I O vs
    let cost := (memberCounted v I).2+(memberCounted v O).2+rest.2+6
    if h : v ∉ I ∧ v ∉ O then (⟨v,h⟩::rest.1, cost) else (rest.1, cost)

theorem free_vertices_counted_value {n : Nat} (I O : List (Fin n)) (vs : List (Fin n)) :
    (freeVerticesCounted I O vs).1 = freeVertexListFrom I O vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v ∉ I ∧ v ∉ O <;> simp [freeVerticesCounted, freeVertexListFrom, h, ih]

theorem free_vertices_counted_bound {n : Nat} (I O : List (Fin n)) (vs : List (Fin n)) :
    (freeVerticesCounted I O vs).2 ≤ vs.length*(3*(I.length+O.length)+8)+1 := by
  induction vs with
  | nil => simp [freeVerticesCounted]
  | cons v vs ih =>
    have hi := member_counted_bound v I
    have ho := member_counted_bound v O
    simp only [freeVerticesCounted]
    split <;> simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

def enumerationCharge {n : Nat} (I O : List (Fin n)) : Nat :=
  (freeVerticesCounted I O (List.finRange n)).2+4*n+10

theorem enumeration_charge_bound {n : Nat} (I O : List (Fin n)) :
    enumerationCharge I O ≤ n*(3*(I.length+O.length)+12)+11 := by
  have h := free_vertices_counted_bound I O (List.finRange n)
  simp only [List.length_finRange] at h
  unfold enumerationCharge
  simp only [Nat.mul_add] at *
  omega

def disjointCounted {n : Nat} (I O : List (Fin n)) : List (Fin n) → Bool × Nat
  | [] => (true, 1)
  | v :: vs =>
    let tests := (memberCounted v I).2+(memberCounted v O).2+6
    if v ∈ I ∧ v ∈ O then (false, tests)
    else let rest := disjointCounted I O vs; (rest.1, tests+rest.2)

theorem disjoint_counted_value {n : Nat} (I O : List (Fin n)) (vs : List (Fin n)) :
    (disjointCounted I O vs).1 = true ↔ ∀ v ∈ vs, v ∈ I → v ∈ O → False := by
  induction vs with
  | nil => simp [disjointCounted]
  | cons v vs ih =>
    by_cases h : v ∈ I ∧ v ∈ O
    · simp [disjointCounted, h]
    · simp [disjointCounted, h, ih]
      grind

theorem disjoint_counted_bound {n : Nat} (I O : List (Fin n)) (vs : List (Fin n)) :
    (disjointCounted I O vs).2 ≤ vs.length*(3*(I.length+O.length)+8)+1 := by
  induction vs with
  | nil => simp [disjointCounted]
  | cons v vs ih =>
    have hi := member_counted_bound v I
    have ho := member_counted_bound v O
    simp only [disjointCounted]
    split <;> simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

theorem disjoint_counted_finrange {n : Nat} (I O : List (Fin n)) :
    (disjointCounted I O (List.finRange n)).1 = true ↔ ForcedDisjoint I O := by
  simp [disjoint_counted_value, ForcedDisjoint]

def forcedEdgeCounted {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) (e : Cut.Edge (Fin n)) :
    Cut.Edge (Fin E.vertices.length) × Nat :=
  let l := contractedVertexCounted I O e.left
  let r := contractedVertexCounted I O e.right
  (⟨E.encode l.1, E.encode r.1, e.capacity⟩,
    l.2+r.2+(indexCounted l.1 E.vertices).2+(indexCounted r.1 E.vertices).2+8)

theorem forced_edge_counted_value {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) (e : Cut.Edge (Fin n)) :
    (forcedEdgeCounted I O E e).1 =
      Cut.mapEdge E.encode (Cut.mapEdge (fun v => contractRoutedVertex I O (.original v)) e) := by
  simp [forcedEdgeCounted, contracted_vertex_counted_value, Cut.mapEdge]

theorem forced_edge_counted_bound {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) (e : Cut.Edge (Fin n)) :
    (forcedEdgeCounted I O E e).2 ≤ 6*(I.length+O.length+E.vertices.length)+20 := by
  have hl := contracted_vertex_counted_bound I O e.left
  have hr := contracted_vertex_counted_bound I O e.right
  have hi := index_counted_bound (contractedVertexCounted I O e.left).1 E.vertices
  have hj := index_counted_bound (contractedVertexCounted I O e.right).1 E.vertices
  dsimp only [forcedEdgeCounted]
  omega

def forcedEdgesCounted {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) :
    List (Cut.Edge (Fin n)) → List (Cut.Edge (Fin E.vertices.length)) × Nat
  | [] => ([], 1)
  | e :: es =>
    let current := forcedEdgeCounted I O E e
    let rest := forcedEdgesCounted I O E es
    (current.1::rest.1, current.2+rest.2+3)

theorem forced_edges_counted_value {n : Nat} (I O : List (Fin n))
    (es : List (Cut.Edge (Fin n))) :
    (forcedEdgesCounted I O (contractEnumeration I O) es).1 = encodedForcedCutEdges es I O := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [forcedEdgesCounted, forced_edge_counted_value, encodedForcedCutEdges,
      forcedCutEdges] at *
    exact ih

theorem forced_edges_counted_bound {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) (es : List (Cut.Edge (Fin n))) :
    (forcedEdgesCounted I O E es).2 ≤ es.length*(6*(I.length+O.length+E.vertices.length)+23)+1 := by
  induction es with
  | nil => simp [forcedEdgesCounted]
  | cons e es ih =>
    have hc := forced_edge_counted_bound I O E e
    simp only [forcedEdgesCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def forcedCutCounted {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) :
    Option (CountedShore n) × Nat :=
  let disjointCharge := (disjointCounted I O (List.finRange n)).2+2*n+4
  if (disjointCounted I O (List.finRange n)).1 then
    let E := contractEnumeration I O
    let edges := forcedEdgesCounted I O E es
    let arcs := Cut.directedImage edges.1
    let s := E.encode .source
    let t := E.encode .sink
    let X := Flow.edmondsKarpCut arcs s t
    let U := liftedShoreCounted I O E (fun v => (X v, 3))
    (some U, disjointCharge+enumerationCharge I O+edges.2+8*es.length+3+
      (indexCounted (.source : ContractVertex I O) E.vertices).2+
      (indexCounted (.sink : ContractVertex I O) E.vertices).2+
      Flow.edmondsKarpCharge arcs s t+8)
  else (none, disjointCharge)

theorem forced_cut_counted_value {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) :
    (forcedCutCounted es I O).1.map shoreValue = forcedCutSolver executableCutEngine es I O := by
  unfold forcedCutCounted forcedCutSolver
  simp only [disjoint_counted_finrange]
  split
  · simp only [forced_edges_counted_value, Option.map_some, lifted_shore_counted_value]
    rfl
  · rfl

def ordinaryQueryBudget (n L : Nat) : Nat := 3*(L+n+2)+11

theorem forced_cut_counted_lookup {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n))
    (U : CountedShore n) (h : (forcedCutCounted es I O).1 = some U) :
    ∀ v, (U v).2 ≤ ordinaryQueryBudget n (I.length+O.length) := by
  unfold forcedCutCounted at h
  simp only [disjoint_counted_finrange] at h
  split at h
  · cases h
    intro v
    have hq := lifted_shore_counted_bound I O (contractEnumeration I O)
      (fun w => (Flow.edmondsKarpCut
        (Cut.directedImage (forcedEdgesCounted I O (contractEnumeration I O) es).1)
        ((contractEnumeration I O).encode .source) ((contractEnumeration I O).encode .sink) w, 3))
      3 (fun _ => Nat.le_refl _) v
    have hn := contract_enumeration_size I O
    unfold ordinaryQueryBudget
    grind
  · simp at h

def ordinaryTotalBudget (n m L : Nat) : Nat :=
  ordinaryFlowBudget n m+200*(n+m+1)*(L+n+3)

theorem forced_cut_counted_charge {n : Nat} (es : List (Cut.Edge (Fin n))) (I O : List (Fin n)) :
    (forcedCutCounted es I O).2 ≤ ordinaryTotalBudget n es.length (I.length+O.length) := by
  have hd := disjoint_counted_bound I O (List.finRange n)
  have he := enumeration_charge_bound I O
  have hm := forced_edges_counted_bound I O (contractEnumeration I O) es
  have hs := index_counted_bound (.source : ContractVertex I O) (contractEnumeration I O).vertices
  have ht := index_counted_bound (.sink : ContractVertex I O) (contractEnumeration I O).vertices
  have hn := contract_enumeration_size I O
  have hf := forced_cut_flow_charge_le es I O
  have hmN := Nat.mul_le_mul_left es.length
    (show 6*(I.length+O.length+(contractEnumeration I O).vertices.length)+23 ≤
      6*(I.length+O.length+(n+2))+23 by omega)
  simp only [List.length_finRange] at hd
  unfold forcedCutCounted
  simp only [disjoint_counted_finrange]
  split
  · rename_i hdis
    simp only [forced_edges_counted_value]
    simp only [forcedCutFlowCharge, hdis, ite_true] at hf
    unfold ordinaryTotalBudget
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *
    grind
  · unfold ordinaryTotalBudget
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *
    grind

end OracleRAM
end Paper2
