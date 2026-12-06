import Paper2.OracleSelectionCost

/-!
Counted construction of the actual anchored, contracted terminal predicate.
Forced-in/out counts and the final sink toggle are computed once. The returned
predicate charges its explicit list-index decode and its terminal-cell query;
it does not recompute the parity construction on every query. The contraction
enumeration is captured as an input and its construction is charged by the
calling network/contraction routine.
-/

namespace Paper2
namespace OracleRAM

def branchTerminals {n : Nat} (G : CompactInstance n) : DensityBranch → Shore n
  | .low0 | .low1 => plusTerminals G
  | .high0 | .high1 => capacityTerminals G

theorem branch_atom_terminal_and_forcing_bounds {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j) :
    F.terminals = branchTerminals G j ∧ F.inside.length ≤ 3 ∧ F.outside.length ≤ 1 := by
  cases j with
  | low0 =>
    have he : F = ⟨plusTerminals G,true,[],[]⟩ := by simpa [branchAtoms] using hF
    subst F
    simp [branchTerminals]
  | low1 =>
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hF
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> simp [branchTerminals]
  | high0 =>
    rcases List.mem_append.mp hF with h | h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      simp [branchTerminals]
    · obtain ⟨I,hI,rfl⟩ := List.mem_map.mp h
      have hl := ((mem_choose_sublists 3 (unitCapacityVertices G) I).mp hI).2
      simp [branchTerminals,hl]
  | high1 =>
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hF
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> simp [branchTerminals]

def branchTerminalsCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch) :
    CountedShore n := fun v => match j with
  | .low0 | .low1 =>
    let d := degreeCounted v G.support
    (decide ((G.capacity v+d.1)%2=1),d.2+5)
  | .high0 | .high1 => (decide (G.capacity v%2=1),3)

theorem branch_terminals_counted_value {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) : shoreValue (branchTerminalsCounted G j) = branchTerminals G j := by
  funext v
  cases j <;> simp [branchTerminalsCounted,shoreValue,branchTerminals,
    degree_counted_value,plusTerminals,capacityTerminals]

theorem branch_terminals_counted_bound {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (v : Fin n) :
    (branchTerminalsCounted G j v).2 ≤ 8*G.support.length+6 := by
  cases j <;> simp [branchTerminalsCounted,degree_counted_operations]

def listShoreCounted {n : Nat} (I : List (Fin n)) : CountedShore n :=
  fun v => memberCounted v I

theorem list_shore_counted_value {n : Nat} (I : List (Fin n)) :
    shoreValue (listShoreCounted I) = listShore I := by
  funext v
  exact member_counted_value v I

theorem list_shore_counted_bound {n : Nat} (I : List (Fin n)) (v : Fin n) :
    (listShoreCounted I v).2 ≤ 3*I.length+1 := member_counted_bound v I

/-- Count true flags by one explicit visit to each list entry. -/
def boolCountCounted (f : α → Bool × Nat) : List α → Nat × Nat
  | [] => (0,1)
  | a :: as =>
    let test := f a
    let rest := boolCountCounted f as
    ((if test.1 then 1 else 0)+rest.1,test.2+rest.2+4)

theorem bool_count_counted_value (f : α → Bool × Nat) (xs : List α) :
    (boolCountCounted f xs).1 = (xs.filter (fun a => (f a).1)).length := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases h : (f a).1 <;> simp [boolCountCounted,h,ih] <;> omega

theorem bool_count_counted_bound (f : α → Bool × Nat) (xs : List α) (K : Nat)
    (hK : ∀ a, (f a).2 ≤ K) :
    (boolCountCounted f xs).2 ≤ xs.length*(K+4)+1 := by
  induction xs with
  | nil => simp [boolCountCounted]
  | cons a as ih =>
    have ha := hK a
    simp only [boolCountCounted,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Recursive list indexing counts every crossed cell. -/
def listGetCounted : (xs : List α) → (i : Nat) → i < xs.length → α × Nat
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | a :: _, 0, _ => (a,2)
  | _ :: as, i+1, h =>
    let rest := listGetCounted as i (by simpa using h)
    (rest.1,rest.2+3)

theorem list_get_counted_value (xs : List α) (i : Nat) (hi : i < xs.length) :
    (listGetCounted xs i hi).1 = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => simpa only [listGetCounted,List.getElem_cons_succ] using ih i (by simpa using hi)

theorem list_get_counted_bound (xs : List α) (i : Nat) (hi : i < xs.length) :
    (listGetCounted xs i hi).2 ≤ 3*xs.length+1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp [listGetCounted]; omega
    | succ i =>
      have ht := ih i (by simpa using hi)
      simp only [listGetCounted,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

def decodeCounted (E : VertexEnumeration V) (i : Fin E.vertices.length) : V × Nat :=
  listGetCounted E.vertices i.val i.isLt

theorem decode_counted_value (E : VertexEnumeration V) (i : Fin E.vertices.length) :
    (decodeCounted E i).1 = E.decode i := list_get_counted_value E.vertices i.val i.isLt

theorem decode_counted_bound (E : VertexEnumeration V) (i : Fin E.vertices.length) :
    (decodeCounted E i).2 ≤ 3*E.vertices.length+1 := list_get_counted_bound E.vertices i.val i.isLt

/-- Both forced terminal sums and their source/sink parity bits are captured once. -/
def baseTerminalsBuilderCounted {n : Nat} (T : CountedShore n) (odd : Bool)
    (I O : List (Fin n)) : (ContractVertex I O → Bool × Nat) × Nat :=
  let inside := terminalIntersectionCounted T (listShoreCounted I) (List.finRange n)
  let outside := terminalIntersectionCounted T (listShoreCounted O) (List.finRange n)
  let sourceFlag := parityBit (inside.1+anchorContribution odd)
  let sinkFlag := parityBit outside.1
  ((fun x => match x with
    | .source => (sourceFlag,1)
    | .sink => (sinkFlag,1)
    | .free v => let t := T v.val; (t.1,t.2+1)),
    inside.2+outside.2+4*n+10)

theorem base_terminals_builder_counted_value {n : Nat} (T : CountedShore n) (odd : Bool)
    (I O : List (Fin n)) :
    (fun x => ((baseTerminalsBuilderCounted T odd I O).1 x).1) =
      contractedBaseTerminals (shoreValue T) odd I O := by
  have hi := terminal_intersection_counted_value T (listShoreCounted I) (List.finRange n)
  have ho := terminal_intersection_counted_value T (listShoreCounted O) (List.finRange n)
  rw [list_shore_counted_value] at hi ho
  funext x
  cases x with
  | source => simp only [baseTerminalsBuilderCounted,hi,contractedBaseTerminals,terminalCount,selectedVertices]
  | sink => simp only [baseTerminalsBuilderCounted,ho,contractedBaseTerminals,terminalCount,selectedVertices]
  | free v => rfl

theorem base_terminals_builder_query_bound {n : Nat} (T : CountedShore n) (odd : Bool)
    (I O : List (Fin n)) (K : Nat) (hT : ∀ v, (T v).2 ≤ K) (x : ContractVertex I O) :
    ((baseTerminalsBuilderCounted T odd I O).1 x).2 ≤ K+1 := by
  cases x with
  | source | sink => simp [baseTerminalsBuilderCounted]
  | free v => exact Nat.add_le_add_right (hT v.val) 1

def baseTerminalsBuildBudget (n K a b : Nat) : Nat := n*(2*K+3*(a+b)+18)+12

theorem base_terminals_builder_construction_bound {n : Nat} (T : CountedShore n)
    (odd : Bool) (I O : List (Fin n)) (K : Nat) (hT : ∀ v, (T v).2 ≤ K) :
    (baseTerminalsBuilderCounted T odd I O).2 ≤ baseTerminalsBuildBudget n K I.length O.length := by
  have hi := terminal_intersection_counted_bound T (listShoreCounted I) (List.finRange n)
    (3*I.length+1) K hT (list_shore_counted_bound I)
  have ho := terminal_intersection_counted_bound T (listShoreCounted O) (List.finRange n)
    (3*O.length+1) K hT (list_shore_counted_bound O)
  simp only [List.length_finRange] at hi ho
  unfold baseTerminalsBuilderCounted baseTerminalsBuildBudget
  grind

def adjustSinkFlag {n : Nat} {I O : List (Fin n)} (toggle : Bool)
    (x : ContractVertex I O) (flag : Bool) : Bool :=
  if toggle then match x with
    | .sink => !flag
    | .source | .free _ => flag
  else flag

theorem adjust_sink_flag_value {n : Nat} {I O : List (Fin n)}
    (T : ContractVertex I O → Bool) (toggle : Bool) :
    (fun x => adjustSinkFlag toggle x (T x)) =
      if toggle then toggleSinkTerminal T else T := by
  cases toggle <;> funext x <;> cases x <;> rfl

/-- Build the final parity predicate with a shared finite contraction enumeration.
Its one-time total-parity pass is charged separately from every subsequent read. -/
def encodedTerminalsBuilderCounted {n : Nat} (T : CountedShore n) (odd : Bool)
    (I O : List (Fin n)) (E : VertexEnumeration (ContractVertex I O)) :
    CountedShore E.vertices.length × Nat :=
  let base := baseTerminalsBuilderCounted T odd I O
  let total := boolCountCounted base.1 E.vertices
  let toggle := parityBit total.1
  ((fun i =>
    let decoded := decodeCounted E i
    let flag := base.1 decoded.1
    (adjustSinkFlag toggle decoded.1 flag.1,decoded.2+flag.2+4)),
    base.2+total.2+3)

theorem encoded_terminals_builder_counted_value {n : Nat} (T : CountedShore n)
    (odd : Bool) (I O : List (Fin n)) (E : VertexEnumeration (ContractVertex I O))
    (hE : E.vertices = contractVertices I O) :
    shoreValue (encodedTerminalsBuilderCounted T odd I O E).1 =
      E.encodeShore (atomicCutTerminals (shoreValue T) odd I O) := by
  have hb := base_terminals_builder_counted_value T odd I O
  have hc := bool_count_counted_value (baseTerminalsBuilderCounted T odd I O).1 E.vertices
  rw [hb,hE] at hc
  have ht : (boolCountCounted (baseTerminalsBuilderCounted T odd I O).1 E.vertices).1 =
      contractTerminalCount (contractedBaseTerminals (shoreValue T) odd I O) (fun _ => true) := by
    simpa [contractTerminalCount,hE] using hc
  funext i
  change adjustSinkFlag
      (parityBit (boolCountCounted (baseTerminalsBuilderCounted T odd I O).1 E.vertices).1)
      (decodeCounted E i).1
      (((baseTerminalsBuilderCounted T odd I O).1 (decodeCounted E i).1).1) = _
  rw [decode_counted_value,ht]
  have hbi := congrFun hb (E.decode i)
  rw [hbi]
  have hadj := congrFun (adjust_sink_flag_value
    (contractedBaseTerminals (shoreValue T) odd I O)
    (parityBit (contractTerminalCount
      (contractedBaseTerminals (shoreValue T) odd I O) (fun _ => true)))) (E.decode i)
  rw [hadj]
  by_cases hodd : contractTerminalCount
      (contractedBaseTerminals (shoreValue T) odd I O) (fun _ => true) % 2 = 1
  · have hp : parityBit (contractTerminalCount
        (contractedBaseTerminals (shoreValue T) odd I O) (fun _ => true)) = true := by
      simp [parityBit,hodd]
    rw [hp]
    simp [VertexEnumeration.encodeShore,atomicCutTerminals,evenContractTerminals,hodd]
  · have hp : parityBit (contractTerminalCount
        (contractedBaseTerminals (shoreValue T) odd I O) (fun _ => true)) = false := by
      simp [parityBit,hodd]
    rw [hp]
    simp [VertexEnumeration.encodeShore,atomicCutTerminals,evenContractTerminals,hodd]

theorem encoded_terminals_builder_query_bound {n : Nat} (T : CountedShore n)
    (odd : Bool) (I O : List (Fin n)) (E : VertexEnumeration (ContractVertex I O))
    (K : Nat) (hT : ∀ v, (T v).2 ≤ K) (i : Fin E.vertices.length) :
    (((encodedTerminalsBuilderCounted T odd I O E).1) i).2 ≤ K+3*E.vertices.length+6 := by
  have hd := decode_counted_bound E i
  have hb := base_terminals_builder_query_bound T odd I O K hT (decodeCounted E i).1
  change (decodeCounted E i).2+
    ((baseTerminalsBuilderCounted T odd I O).1 (decodeCounted E i).1).2+4 ≤ _
  omega

def encodedTerminalsBuildBudget (n K a b V : Nat) : Nat :=
  baseTerminalsBuildBudget n K a b + V*(K+5)+4

theorem encoded_terminals_builder_construction_bound {n : Nat} (T : CountedShore n)
    (odd : Bool) (I O : List (Fin n)) (E : VertexEnumeration (ContractVertex I O))
    (K : Nat) (hT : ∀ v, (T v).2 ≤ K) :
    (encodedTerminalsBuilderCounted T odd I O E).2 ≤
      encodedTerminalsBuildBudget n K I.length O.length E.vertices.length := by
  have hb := base_terminals_builder_construction_bound T odd I O K hT
  have hc := bool_count_counted_bound (baseTerminalsBuilderCounted T odd I O).1
    E.vertices (K+1) (base_terminals_builder_query_bound T odd I O K hT)
  change (baseTerminalsBuilderCounted T odd I O).2+
    (boolCountCounted (baseTerminalsBuilderCounted T odd I O).1 E.vertices).2+3 ≤ _
  unfold encodedTerminalsBuildBudget
  have he : K+1+4 = K+5 := by omega
  rw [he] at hc
  omega

def encodedAtomicTerminalsCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (F : AtomicDescriptor n) :
    CountedShore (contractEnumeration F.inside F.outside).vertices.length × Nat :=
  encodedTerminalsBuilderCounted (branchTerminalsCounted G j) F.odd F.inside F.outside
    (contractEnumeration F.inside F.outside)

theorem encoded_atomic_terminals_counted_value {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j) :
    shoreValue (encodedAtomicTerminalsCounted G j F).1 = encodedAtomicTerminals F := by
  have h := encoded_terminals_builder_counted_value (branchTerminalsCounted G j) F.odd
    F.inside F.outside (contractEnumeration F.inside F.outside) rfl
  rw [branch_terminals_counted_value] at h
  have hf := (branch_atom_terminal_and_forcing_bounds G j F hF).1
  simpa only [encodedAtomicTerminalsCounted,encodedAtomicTerminals,hf] using h

def terminalQueryBudget (n m : Nat) : Nat := 8*m+3*n+20

theorem encoded_atomic_terminals_counted_query_bound {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (F : AtomicDescriptor n)
    (i : Fin (contractEnumeration F.inside F.outside).vertices.length) :
    ((encodedAtomicTerminalsCounted G j F).1 i).2 ≤ terminalQueryBudget n G.support.length := by
  have h := encoded_terminals_builder_query_bound (branchTerminalsCounted G j) F.odd
    F.inside F.outside (contractEnumeration F.inside F.outside) (8*G.support.length+6)
    (branch_terminals_counted_bound G j) i
  have he := contract_enumeration_size F.inside F.outside
  unfold terminalQueryBudget
  exact Nat.le_trans h (by omega)

def terminalConstructionBudget (n m : Nat) : Nat := 32*(n+2)*(m+2)

theorem encoded_atomic_terminals_counted_construction_bound {n : Nat} (G : CompactInstance n)
    (j : DensityBranch) (F : AtomicDescriptor n) (hF : F ∈ branchAtoms G j) :
    (encodedAtomicTerminalsCounted G j F).2 ≤ terminalConstructionBudget n G.support.length := by
  have h := encoded_terminals_builder_construction_bound (branchTerminalsCounted G j) F.odd
    F.inside F.outside (contractEnumeration F.inside F.outside) (8*G.support.length+6)
    (branch_terminals_counted_bound G j)
  have hforce := branch_atom_terminal_and_forcing_bounds G j F hF
  have hV := contract_enumeration_size F.inside F.outside
  have h₁ := Nat.mul_le_mul_left n
    (show 2*(8*G.support.length+6)+3*(F.inside.length+F.outside.length)+18 ≤
      2*(8*G.support.length+6)+3*4+18 by omega)
  have h₂ := Nat.mul_le_mul_right (8*G.support.length+6+5) hV
  change (encodedTerminalsBuilderCounted (branchTerminalsCounted G j) F.odd F.inside F.outside
    (contractEnumeration F.inside F.outside)).2 ≤ _
  unfold encodedTerminalsBuildBudget baseTerminalsBuildBudget at h
  unfold terminalConstructionBudget
  grind

end OracleRAM
end Paper2
