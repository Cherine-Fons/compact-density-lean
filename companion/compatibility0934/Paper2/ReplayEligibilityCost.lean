import Paper2.AtomicReplayCertificate
import Paper2.StoredShoreCost

/-! Measured eligibility guard for the ordered Algorithm 1 descriptor replay. -/

namespace Paper2.AtomicReplay

open OracleRAM StoredShoreCost
variable {n : Nat}

/-- Short-circuit list traversal. The charge includes the inspected cell and control transfer. -/
private def anyVisit {α : Type} (f : α → Bool × Nat) : List α → Bool × Nat
  | [] => (false,1)
  | v :: vs =>
    let t := f v
    if t.1 then (true,t.2+3) else
      let r := anyVisit f vs
      (r.1,t.2+r.2+3)

private theorem any_value {α : Type} (f : α → Bool × Nat) (vs : List α) :
    (anyVisit f vs).1 = vs.any (fun v => (f v).1) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases he : (f v).1 <;> simp [anyVisit,he,ih]

private theorem any_cost {α : Type} (f : α → Bool × Nat) (vs : List α) (K : Nat)
    (h : ∀ v, (f v).2 ≤ K) : (anyVisit f vs).2 ≤ vs.length*(K+3)+1 := by
  induction vs with
  | nil => simp [anyVisit]
  | cons v vs ih =>
    have hv := h v
    simp only [anyVisit, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega

/-- T(v) is read from the measured table. The two forced lists are queried only on paths that
still permit v to be free; their scans use the supplied order. -/
private def freeTest (T : CountedShore n) (I O : List (Fin n)) (v : Fin n) : Bool × Nat :=
  let t := T v
  if t.1 then
    let i := memberCounted v I
    if i.1 then (false,t.2+i.2+3) else
      let o := memberCounted v O
      (!o.1,t.2+i.2+o.2+4)
  else (false,t.2+1)

private theorem free_value (T : CountedShore n) (I O : List (Fin n)) (v : Fin n) :
    (freeTest T I O v).1 = freeTerminalTest (shoreValue T) I O v := by
  cases ht : (T v).1 <;> by_cases hi : v ∈ I <;>
    simp [freeTest,ht,hi,freeTerminalTest,shoreValue,member_counted_value]

private theorem free_cost (table : Vector Bool n) (I O : List (Fin n)) (v : Fin n)
    (hi : I.length ≤ 3) (ho : O.length ≤ 1) : (freeTest (query table) I O v).2 ≤ 19 := by
  have hI := member_counted_bound v I
  have hO := member_counted_bound v O
  simp only [freeTest,query_operations]
  split <;> first | omega | split <;> omega

/-- The inside-list overlap check precedes all terminal construction. For disjoint lists, build
one actual table of terminal bits, seek the first free terminal, then test forced-inside parity
only if there was none. Each new vertex iterator, table pass, membership search, parity operation,
branch, and result is charged. No arbitrary terminal predicate receives an assumed unit charge. -/
def eligibleCounted (G : CompactInstance n) (j : DensityBranch) (F : AtomicDescriptor n) : Bool × Nat :=
  let clash := anyVisit (fun v => memberCounted v F.outside) F.inside
  if clash.1 then (false,clash.2+2) else
    let table := materialize (branchTerminalsCounted G j)
    let T := query table.value
    let free := anyVisit (freeTest T F.inside F.outside) (List.finRange n)
    let spent := clash.2+table.operations+free.2+2*n+6
    if free.1 then (true,spent) else
      let count := terminalIntersectionCounted T (listShoreCounted F.inside) (List.finRange n)
      (decide (count.1 % 2 = if F.odd then 1 else 0),spent+count.2+2*n+6)

/-- Equality of the complete computed Boolean, for every descriptor actually generated. -/
theorem eligible_counted_value (G : CompactInstance n) (j : DensityBranch) (F : AtomicDescriptor n)
    (hF : F ∈ branchAtoms G j) : (eligibleCounted G j F).1 = eligible F := by
  let table := materialize (branchTerminalsCounted G j)
  have ht : shoreValue (query table.value) = F.terminals :=
    (materialize_query_value _).trans ((branch_terminals_counted_value G j).trans
      (branch_atom_terminal_and_forcing_bounds G j F hF).1.symm)
  have hclash : (anyVisit (fun v => memberCounted v F.outside) F.inside).1 =
      !(forcedDisjointTest F.inside F.outside) := by
    rw [any_value]
    simp [forcedDisjointTest,member_counted_value,List.any_eq_not_all_not]
  have hfree : (anyVisit (freeTest (query table.value) F.inside F.outside) (List.finRange n)).1 =
      (List.finRange n).any (freeTerminalTest F.terminals F.inside F.outside) := by
    simp only [any_value,free_value,ht]
  have hpar := terminal_intersection_counted_value (query table.value) (listShoreCounted F.inside) (List.finRange n)
  rw [ht,list_shore_counted_value] at hpar
  change _ = terminalCount F.terminals (listShore F.inside) at hpar
  unfold eligibleCounted
  dsimp only
  dsimp only [table] at hfree hpar
  simp only [hclash,hfree,hpar,eligible]
  cases forcedDisjointTest F.inside F.outside <;>
    cases (List.finRange n).any (freeTerminalTest F.terminals F.inside F.outside) <;> rfl

/-- One descriptor costs O(n(m+1)+1) here, including materializing its terminal table. -/
theorem eligible_counted_local (G : CompactInstance n) (j : DensityBranch) (F : AtomicDescriptor n)
    (hF : F ∈ branchAtoms G j) : (eligibleCounted G j F).2 ≤ n*(8*G.support.length+80)+60 := by
  have hf := branch_atom_terminal_and_forcing_bounds G j F hF
  let table := materialize (branchTerminalsCounted G j)
  have hclash := any_cost (fun v => memberCounted v F.outside) F.inside 4 (fun v => by
    have hm := member_counted_bound v F.outside; omega)
  have hc : (anyVisit (fun v => memberCounted v F.outside) F.inside).2 ≤ 22 := by omega
  have ht := materialize_operations (branchTerminalsCounted G j) (8*G.support.length+6)
    (branch_terminals_counted_bound G j)
  change table.operations ≤ n*(8*G.support.length+6+4)+3 at ht
  have hv := any_cost (freeTest (query table.value) F.inside F.outside) (List.finRange n) 19
    (fun v => free_cost _ _ _ v hf.2.1 hf.2.2)
  have hp := terminal_intersection_counted_bound (query table.value) (listShoreCounted F.inside) (List.finRange n) 10 1
    (query_read_bound _) (fun v => by have hi := list_shore_counted_bound F.inside v; omega)
  simp only [List.length_finRange] at hv hp
  unfold eligibleCounted
  dsimp only
  dsimp only [table] at ht hv hp
  simp only [Nat.mul_add] at ht ⊢
  split
  · dsimp only; omega
  · split <;> dsimp only <;> omega

/-- A deliberately loose per-descriptor envelope used by the composed guarded oracle. -/
theorem eligible_counted_operations (G : CompactInstance n) (j : DensityBranch) (F : AtomicDescriptor n)
    (hF : F ∈ branchAtoms G j) :
    (eligibleCounted G j F).2 ≤ 1000*(n+4)*(G.support.length+n+4)^2 := by
  have h := eligible_counted_local G j F hF
  have he : 8*G.support.length+80 ≤ 1000*(G.support.length+n+4) := by omega
  have hm := Nat.mul_le_mul_left n he
  have hsq : G.support.length+n+4 ≤ (G.support.length+n+4)^2 := by
    have hp := Nat.mul_le_mul_left (G.support.length+n+4) (show 1 ≤ G.support.length+n+4 by omega)
    simpa [Nat.pow_succ] using hp
  have hmul := Nat.mul_le_mul_left (1000*(n+4)) hsq
  grind

end Paper2.AtomicReplay
