import Paper2.ForcedContraction

/-!
Explicit finite contracted vertices and parity anchoring. Forced lists denote
sets; their terminal counts use the canonical input vertex enumeration, so
repeated forced-list entries cannot affect parity.
-/
namespace Paper2

def freeVertexListFrom {n : Nat} (I O : List (Fin n)) : List (Fin n) → List (FreeVertex I O)
  | [] => []
  | v :: vs => if h : v ∉ I ∧ v ∉ O then ⟨v,h⟩ :: freeVertexListFrom I O vs
      else freeVertexListFrom I O vs

def freeVertexList {n : Nat} (I O : List (Fin n)) := freeVertexListFrom I O (List.finRange n)

def contractVertices {n : Nat} (I O : List (Fin n)) : List (ContractVertex I O) :=
  .source :: .sink :: (freeVertexList I O).map ContractVertex.free

theorem free_vertex_values {n : Nat} (I O : List (Fin n)) (vs : List (Fin n)) :
    (freeVertexListFrom I O vs).map Subtype.val =
      vs.filter (fun v => decide (v ∉ I ∧ v ∉ O)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v ∉ I ∧ v ∉ O <;> simp [freeVertexListFrom, h, ih]

theorem free_vertex_list_length_le {n : Nat} (I O : List (Fin n)) :
    (freeVertexList I O).length ≤ n := by
  have h := congrArg List.length (free_vertex_values I O (List.finRange n))
  have hf := List.length_filter_le (fun v : Fin n => decide (v ∉ I ∧ v ∉ O)) (List.finRange n)
  simp only [List.length_map, List.length_finRange] at *
  unfold freeVertexList
  omega

theorem contracted_vertex_count_le {n : Nat} (I O : List (Fin n)) :
    (contractVertices I O).length ≤ n+2 := by
  have h := free_vertex_list_length_le I O
  simp [contractVertices]; omega

private theorem mem_free_vertex_list_from {n : Nat} (I O : List (Fin n))
    (vs : List (Fin n)) (v : FreeVertex I O) :
    v ∈ freeVertexListFrom I O vs ↔ v.val ∈ vs := by
  induction vs with
  | nil => simp [freeVertexListFrom]
  | cons w vs ih =>
    by_cases hw : w ∉ I ∧ w ∉ O
    · rw [freeVertexListFrom, dite_eq_left hw]
      simp only [List.mem_cons, ih]
      constructor
      · intro hx
        rcases hx with hx | hx
        · exact Or.inl (congrArg Subtype.val hx)
        · exact Or.inr hx
      · intro hx
        rcases hx with hx | hx
        · exact Or.inl (show v = (⟨w,hw⟩ : FreeVertex I O) from Subtype.ext hx)
        · exact Or.inr hx
    · rw [freeVertexListFrom, dite_eq_right hw]
      have hv : v.val ≠ w := by intro h; subst w; exact hw v.property
      simp [ih, hv]

theorem mem_contract_vertices {n : Nat} (I O : List (Fin n)) (v : ContractVertex I O) :
    v ∈ contractVertices I O := by
  cases v with
  | source => simp [contractVertices]
  | sink => simp [contractVertices]
  | free v =>
    have hv : v ∈ freeVertexList I O :=
      (mem_free_vertex_list_from I O (List.finRange n) v).mpr (List.mem_finRange v.val)
    simp [contractVertices, hv]

def contractTerminalCount {n : Nat} {I O : List (Fin n)}
    (T X : ContractVertex I O → Bool) : Nat :=
  (((contractVertices I O).filter X).filter T).length

def freeTerminalCount {n : Nat} (I O : List (Fin n)) (T U : Shore n) : Nat :=
  ((freeVertexList I O).filter (fun v => U v.val && T v.val)).length

private theorem selected_terminals_partition_list {n : Nat} (I O : List (Fin n))
    (T U : Shore n) (hI : ∀ v ∈ I, U v = true) (hO : ∀ v ∈ O, U v = false)
    (vs : List (Fin n)) :
    ((vs.filter U).filter T).length =
      ((vs.filter (listShore I)).filter T).length +
        ((freeVertexListFrom I O vs).filter (fun v => U v.val && T v.val)).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hi : v ∈ I
    · have hu := hI v hi
      have hf : ¬ (v ∉ I ∧ v ∉ O) := fun h => h.1 hi
      cases ht : T v <;> simp [listShore, freeVertexListFrom, hi, hu, ht] at * <;> omega
    · by_cases ho : v ∈ O
      · have hu := hO v ho
        have hf : ¬ (v ∉ I ∧ v ∉ O) := fun h => h.2 ho
        simp [listShore, freeVertexListFrom, hi, ho, hu] at * <;> omega
      · have hf : v ∉ I ∧ v ∉ O := ⟨hi,ho⟩
        cases hu : U v <;> cases ht : T v <;>
          simp [listShore, freeVertexListFrom, hi, ho, hu, ht] at * <;> omega

/-- Actual selected terminals split into forced-inside and free vertices. -/
theorem selected_terminals_partition {n : Nat} (I O : List (Fin n)) (T U : Shore n)
    (hI : ∀ v ∈ I, U v = true) (hO : ∀ v ∈ O, U v = false) :
    terminalCount T U = terminalCount T (listShore I) + freeTerminalCount I O T U := by
  exact selected_terminals_partition_list I O T U hI hO (List.finRange n)

def parityBit (k : Nat) : Bool := decide (k % 2 = 1)

theorem parity_bit_value (k : Nat) : (if parityBit k then 1 else 0) = k % 2 := by
  have hm := Nat.mod_lt k (by decide : 0<2)
  by_cases h : k%2=1 <;> simp [parityBit, h] <;> omega

/-- The isolated forced-inside anchor contributes one exactly for an even
request. Its contraction into source has no incident capacity. -/
def anchorContribution (odd : Bool) : Nat := if odd then 0 else 1

def contractedBaseTerminals {n : Nat} (T : Shore n) (odd : Bool) (I O : List (Fin n)) :
    ContractVertex I O → Bool
  | .source => parityBit (terminalCount T (listShore I) + anchorContribution odd)
  | .sink => parityBit (terminalCount T (listShore O))
  | .free v => T v.val

private theorem free_filter_map {n : Nat} (I O : List (Fin n)) (T U : Shore n) :
    ((((freeVertexList I O).map ContractVertex.free).filter (descendShore I O U)).filter
      (contractedBaseTerminals T odd I O)).length = freeTerminalCount I O T U := by
  have gen (vs : List (FreeVertex I O)) :
      (((vs.map ContractVertex.free).filter (descendShore I O U)).filter
        (contractedBaseTerminals T odd I O)).length =
      (vs.filter (fun v => U v.val && T v.val)).length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      cases hu : U v.val <;> cases ht : T v.val <;>
        simp [descendShore, contractedBaseTerminals, hu, ht] at * <;> omega
  exact gen _

private theorem contracted_base_count {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (U : Shore n) :
    contractTerminalCount (contractedBaseTerminals T odd I O) (descendShore I O U) =
      (if parityBit (terminalCount T (listShore I)+anchorContribution odd) then 1 else 0) +
        freeTerminalCount I O T U := by
  have hsrc : descendShore I O U .source = true := rfl
  have hsnk : descendShore I O U .sink = false := rfl
  have hterm : contractedBaseTerminals T odd I O .source =
      parityBit (terminalCount T (listShore I)+anchorContribution odd) := rfl
  unfold contractTerminalCount contractVertices
  simp only [List.filter_cons, hsrc, hsnk, hterm, Bool.false_eq_true, ite_true, ite_false]
  cases hb : parityBit (terminalCount T (listShore I)+anchorContribution odd) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]
  all_goals rw [free_filter_map]
  all_goals omega

/-- The base terminal intersection is the desired shore parity, with the
forced anchor toggling even requests to odd. -/
theorem contracted_base_parity {n : Nat} (T : Shore n) (odd : Bool) (I O : List (Fin n))
    (U : Shore n) (hI : ∀ v ∈ I, U v = true) (hO : ∀ v ∈ O, U v = false) :
    contractTerminalCount (contractedBaseTerminals T odd I O) (descendShore I O U) % 2 =
      (terminalCount T U + anchorContribution odd) % 2 := by
  rw [contracted_base_count, parity_bit_value]
  have hp := selected_terminals_partition I O T U hI hO
  omega


/-- Toggle only the sink's terminal flag. -/
def toggleSinkTerminal {n : Nat} {I O : List (Fin n)}
    (T : ContractVertex I O → Bool) : ContractVertex I O → Bool
  | .source => T .source
  | .sink => !T .sink
  | .free v => T (.free v)

theorem sink_toggle_preserves_intersection {n : Nat} {I O : List (Fin n)}
    (T X : ContractVertex I O → Bool) (hX : ContractSourceShore X) :
    contractTerminalCount (toggleSinkTerminal T) X = contractTerminalCount T X := by
  have he : (fun v => toggleSinkTerminal T v && X v) = (fun v => T v && X v) := by
    funext v
    cases v with
    | source => rfl
    | sink => simp [toggleSinkTerminal, hX.2]
    | free v => rfl
  simp only [contractTerminalCount, List.filter_filter, he]

private theorem toggle_free_filter {n : Nat} {I O : List (Fin n)}
    (T : ContractVertex I O → Bool) (vs : List (FreeVertex I O)) :
    ((vs.map ContractVertex.free).filter (toggleSinkTerminal T)).length =
      ((vs.map ContractVertex.free).filter T).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases ht : T (.free v) <;> simp [toggleSinkTerminal, ht, ih]

/-- Toggling one actual sink changes the parity of the terminal set. -/
theorem sink_toggle_cardinality_parity {n : Nat} {I O : List (Fin n)}
    (T : ContractVertex I O → Bool) :
    contractTerminalCount (toggleSinkTerminal T) (fun _ => true) % 2 =
      (contractTerminalCount T (fun _ => true) + 1) % 2 := by
  have hfilter (vs : List (ContractVertex I O)) : vs.filter (fun _ => true) = vs := by simp
  unfold contractTerminalCount contractVertices
  simp only [hfilter]
  have hs : toggleSinkTerminal T .source = T .source := rfl
  have ht : toggleSinkTerminal T .sink = !T .sink := rfl
  cases hsource : T .source <;> cases hsink : T .sink <;>
    simp only [List.filter_cons, hs, ht, hsource, hsink, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false, List.length_cons, toggle_free_filter] <;> omega

/-- Enforce even total terminal cardinality without changing any source-shore
intersection. The original terminal set may contain source or sink. -/
def evenContractTerminals {n : Nat} {I O : List (Fin n)}
    (T : ContractVertex I O → Bool) : ContractVertex I O → Bool :=
  if contractTerminalCount T (fun _ => true) % 2 = 1 then toggleSinkTerminal T else T

theorem even_contract_terminals_cardinality {n : Nat} {I O : List (Fin n)}
    (T : ContractVertex I O → Bool) :
    contractTerminalCount (evenContractTerminals T) (fun _ => true) % 2 = 0 := by
  have hm := Nat.mod_lt (contractTerminalCount T (fun _ => true)) (by decide : 0<2)
  by_cases h : contractTerminalCount T (fun _ => true) % 2 = 1
  · rw [evenContractTerminals, ite_eq_left h, sink_toggle_cardinality_parity]
    omega
  · rw [evenContractTerminals, ite_eq_right h]
    omega

theorem even_contract_terminals_intersection {n : Nat} {I O : List (Fin n)}
    (T X : ContractVertex I O → Bool) (hX : ContractSourceShore X) :
    contractTerminalCount (evenContractTerminals T) X = contractTerminalCount T X := by
  unfold evenContractTerminals
  split
  · exact sink_toggle_preserves_intersection T X hX
  · rfl

def atomicCutTerminals {n : Nat} (T : Shore n) (odd : Bool) (I O : List (Fin n)) :
    ContractVertex I O → Bool := evenContractTerminals (contractedBaseTerminals T odd I O)

theorem atomic_cut_terminal_cardinality_even {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) :
    contractTerminalCount (atomicCutTerminals T odd I O) (fun _ => true) % 2 = 0 :=
  even_contract_terminals_cardinality _

/-- Forward shore membership and odd terminal intersection are exactly the
original atomic parity condition. -/
theorem atomic_parity_descends {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (U : Shore n)
    (hI : ∀ v ∈ I, U v = true) (hO : ∀ v ∈ O, U v = false) :
    AtomicFamily T odd I O U ↔
      contractTerminalCount (atomicCutTerminals T odd I O) (descendShore I O U) % 2 = 1 := by
  rw [atomicCutTerminals, even_contract_terminals_intersection _ _ (descend_source_shore I O U),
    contracted_base_parity T odd I O U hI hO]
  constructor
  · intro hU
    have hp := hU.2.2
    cases odd <;> simp only [anchorContribution, Bool.false_eq_true, ite_true, ite_false] at * <;> omega
  · intro hp
    refine ⟨hI,hO,?_⟩
    cases odd <;> simp only [anchorContribution, Bool.false_eq_true, ite_true, ite_false] at * <;> omega

/-- Every odd source cut lifts to one atomic shore and conversely. -/
theorem atomic_parity_lifts {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (hd : ForcedDisjoint I O)
    (X : ContractVertex I O → Bool) (hX : ContractSourceShore X) :
    AtomicFamily T odd I O (liftShore I O X) ↔
      contractTerminalCount (atomicCutTerminals T odd I O) X % 2 = 1 := by
  have h := atomic_parity_descends T odd I O (liftShore I O X)
    (lift_forced_inside I O X hX) (lift_forced_outside I O hd X hX)
  rwa [descend_lift_shore I O X hX] at h

/-- Exact feasibility correspondence; source/sink and the parity set may overlap. -/
theorem atomic_cut_feasible_iff {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (hd : ForcedDisjoint I O) :
    (∃ U, AtomicFamily T odd I O U) ↔
      ∃ X : ContractVertex I O → Bool, ContractSourceShore X ∧
        contractTerminalCount (atomicCutTerminals T odd I O) X % 2 = 1 := by
  constructor
  · rintro ⟨U,hU⟩
    exact ⟨descendShore I O U,descend_source_shore I O U,
      (atomic_parity_descends T odd I O U hU.1 hU.2.1).mp hU⟩
  · rintro ⟨X,hX,hodd⟩
    exact ⟨liftShore I O X,(atomic_parity_lifts T odd I O hd X hX).mpr hodd⟩


/-- The contracted enumeration counts each actual contraction class once. -/
theorem free_vertex_list_nodup {n : Nat} (I O : List (Fin n)) :
    (freeVertexList I O).Nodup := by
  have hm : ((freeVertexList I O).map Subtype.val).Nodup := by
    rw [freeVertexList, free_vertex_values]
    exact List.Pairwise.filter _ (List.nodup_finRange n)
  exact List.Pairwise.of_map Subtype.val (fun a b hne he => hne (congrArg Subtype.val he)) hm

theorem contract_vertices_nodup {n : Nat} (I O : List (Fin n)) :
    (contractVertices I O).Nodup := by
  have hm : ((freeVertexList I O).map ContractVertex.free).Nodup :=
    List.Pairwise.map ContractVertex.free (fun a b hne he => hne (ContractVertex.free.inj he))
      (free_vertex_list_nodup I O)
  simp only [contractVertices, List.nodup_cons]
  refine ⟨?_,?_,hm⟩
  · simp
  · simp

end Paper2
