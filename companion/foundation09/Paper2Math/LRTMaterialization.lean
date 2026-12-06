import Paper2Math.LRTCost
import Init.Data.Vector.Lemmas

/-!
Materialized reduced edge and terminal arrays. The incidence-parity values
are evaluated once by counted finite scans. The subsequent tree and blossom
scanner therefore read stored scalar data, rather than recomputing those
incidence sums at every terminal query. Original input scalar tables and the
explicit edge-index equivalence form this module's input representation.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math.LRT.RAM
open Paper2 Paper2.OracleRAM Paper2Math.GomoryHu

def vectorCharged {α : Type} {k : Nat} (f : Fin k → α × Nat) : Vector α k × Nat :=
  let a := Vector.ofFn f
  (a.map Prod.fst,(a.toList.map Prod.snd).sum+8*k+1)

theorem vector_charged_value {α : Type} {k : Nat} (f : Fin k → α × Nat) (i : Fin k) :
    (vectorCharged f).1[i] = (f i).1 := by
  simp [vectorCharged]

theorem vector_charged_bound {α : Type} {k : Nat} (f : Fin k → α × Nat)
    (B : Nat) (hB : ∀ i,(f i).2 ≤ B) :
    (vectorCharged f).2 ≤ k*(B+8)+1 := by
  have h := sum_uniform_nat_bound (Vector.ofFn f).toList Prod.snd B (by
    intro p hp
    simp only [Vector.toList_ofFn,List.mem_ofFn] at hp
    obtain ⟨i,rfl⟩ := hp
    exact hB i)
  simp only [Vector.length_toList] at h
  unfold vectorCharged
  dsimp only
  simp only [Nat.mul_add] at *
  omega

structure ReducedRow (n : Nat) where
  left : Fin n
  right : Fin n
  weight : Nat
  fee : Nat
  allowed : Bool

structure ReducedTable (n m : Nat) where
  edges : Vector (ReducedRow n) m
  terminals : Vector (ZMod 2) n

def ReducedTable.toInstance {n m : Nat} {E : Type}
    (T : ReducedTable n m) (index : E ≃ Fin m) (order : InputOrder E) : ReducedInstance (Fin n) E where
  order := order
  left e := T.edges[index e].left
  right e := T.edges[index e].right
  weight e := T.edges[index e].weight
  fee e := T.edges[index e].fee
  allowed e := T.edges[index e].allowed
  terminal v := T.terminals[v]

variable {n m : Nat} {E : Type} [Fintype E] [DecidableEq E]

def reducedRowCharged (D : OriginalInstance (Fin n) E) (e : E) : ReducedRow n × Nat :=
  let c₀ := D.cost0 e
  let c₁ := D.cost1 e
  let allowed := D.allowed e
  let b := allowed && decide (c₁<c₀)
  (⟨D.left e,D.right e,if b then c₁ else c₀,
    if b then c₀-c₁ else c₁-c₀,allowed⟩,30)

def reducedTerminalCharged (D : OriginalInstance (Fin n) E) (v : Fin n) : ZMod 2 × Nat :=
  let r := sumCharged (fun e =>
    ((if baseline D e then
      (if D.left e=v then 1 else 0)+(if D.right e=v then 1 else 0) else 0 : ZMod 2),30))
    D.order.items
  (D.terminal v+r.1,r.2+2*Fintype.card E+8)

omit [DecidableEq E] in
theorem reduced_terminal_charged_value (D : OriginalInstance (Fin n) E) (v : Fin n) :
    (reducedTerminalCharged D v).1 = (reduced D).terminal v := by
  simp [reducedTerminalCharged,sum_charged_value,reduced,incidenceParity,baselineSet,
    Finset.sum_filter]

omit [DecidableEq E] in
theorem reduced_terminal_charged_bound (D : OriginalInstance (Fin n) E) (v : Fin n) :
    (reducedTerminalCharged D v).2 ≤ 36*Fintype.card E+9 := by
  have h := sum_charged_bound (fun e =>
    ((if baseline D e then
      (if D.left e=v then 1 else 0)+(if D.right e=v then 1 else 0) else 0 : ZMod 2),30))
    D.order.items 30 (by intros; omega)
  simp only [InputOrder.length_items] at h
  unfold reducedTerminalCharged
  dsimp only
  omega

def normalizeTableCharged (D : OriginalInstance (Fin n) E) (index : E ≃ Fin m) :
    ReducedTable n m × Nat :=
  let es := vectorCharged (fun i => reducedRowCharged D (index.symm i))
  let ts := vectorCharged (reducedTerminalCharged D)
  (⟨es.1,ts.1⟩,es.2+ts.2+10)

omit [DecidableEq E] in
theorem normalize_table_charged_value (D : OriginalInstance (Fin n) E)
    (index : E ≃ Fin m) :
    (normalizeTableCharged D index).1.toInstance index D.order = reduced D := by
  unfold normalizeTableCharged ReducedTable.toInstance
  dsimp only
  congr 1
  · funext e
    simp [vectorCharged,reducedRowCharged]
  · funext e
    simp [vectorCharged,reducedRowCharged]
  · funext e
    simp [vectorCharged,reducedRowCharged,baseline]
  · funext e
    simp [vectorCharged,reducedRowCharged,baseline]
  · funext e
    simp [vectorCharged,reducedRowCharged]
  · funext v
    change (vectorCharged (reducedTerminalCharged D)).1[v] = (reduced D).terminal v
    exact (vector_charged_value _ _).trans (reduced_terminal_charged_value D v)

omit [DecidableEq E] in
theorem normalize_table_charged_bound (D : OriginalInstance (Fin n) E)
    (index : E ≃ Fin m) :
    (normalizeTableCharged D index).2 ≤ 100*(n+1)*(m+1) := by
  have he := vector_charged_bound (fun i => reducedRowCharged D (index.symm i)) 30 (by
    intros
    rfl)
  have ht := vector_charged_bound (reducedTerminalCharged D)
    (36*Fintype.card E+9) (reduced_terminal_charged_bound D)
  have hc : Fintype.card E=m := by
    simpa using Fintype.card_congr index
  rw [hc] at ht
  unfold normalizeTableCharged
  dsimp only
  nlinarith

def switchFlipsCharged (D : OriginalInstance (Fin n) E)
    (U : ChargedShore n) (F : Finset E) : Finset E × Nat :=
  let fs := filterCounted (fun e =>
    let a := U (D.left e)
    let b := U (D.right e)
    (xor (decide (e∈F)) (baseline D e && xor a.1 b.1),
      3*(F.card+1)+a.2+b.2+20)) D.order.items
  (fs.1.toFinset,fs.2+3*fs.1.length*(fs.1.length+1)+2*Fintype.card E+5)

theorem switch_flips_charged_value (D : OriginalInstance (Fin n) E)
    (U : ChargedShore n) (F : Finset E) :
    (switchFlipsCharged D U F).1 = switchFlips D (fun v => (U v).1) F := by
  classical
  ext e
  simp only [switchFlipsCharged,filter_counted_value,List.mem_toFinset,List.mem_filter,
    InputOrder.mem_items,true_and]
  by_cases hF : e ∈ F <;>
    cases hb : baseline D e <;>
    cases hl : (U (D.left e)).1 <;>
    cases hr : (U (D.right e)).1 <;>
    simp [switchFlips,Finset.mem_symmDiff,baselineCut,baselineSet,crossing,reduced,hF,hb,hl,hr]

theorem switch_flips_charged_bound (D : OriginalInstance (Fin n) E)
    (U : ChargedShore n) (F : Finset E) (q : Nat) (hU : ∀ v,(U v).2 ≤ q) :
    (switchFlipsCharged D U F).2 ≤
      Fintype.card E*(6*Fintype.card E+2*q+32)+6 := by
  let f := fun e =>
    (xor (decide (e∈F)) (baseline D e && xor (U (D.left e)).1 (U (D.right e)).1),
      3*(F.card+1)+(U (D.left e)).2+(U (D.right e)).2+20)
  have hb := filter_counted_bound f D.order.items (3*(F.card+1)+2*q+20)
    (by intro e _; have := hU (D.left e); have := hU (D.right e); dsimp [f]; omega)
  have hl : (filterCounted f D.order.items).1.length ≤ Fintype.card E := by
    rw [filter_counted_value]
    exact (List.length_filter_le _ _).trans (by simp)
  have hc := Finset.card_le_univ F
  simp only [InputOrder.length_items] at hb
  change (filterCounted f D.order.items).2+
    3*(filterCounted f D.order.items).1.length*
      ((filterCounted f D.order.items).1.length+1)+2*Fintype.card E+5 ≤ _
  have hm := Nat.mul_le_mul_left (Fintype.card E) (show 3*(F.card+1)+2*q+20+4 ≤
    3*Fintype.card E+2*q+27 by omega)
  have hll := Nat.mul_le_mul hl hl
  nlinarith

/-- Cached original tables are normalized once, followed by the single-tree
solver. The final selected flip set is reconstructed by an actual finite scan. -/
def fullOriginalCharged (root : Fin n) (D : OriginalInstance (Fin n) E)
    (index : E ≃ Fin m) : Option (Shore n × Finset E) × Nat :=
  let normalized := normalizeTableCharged D index
  let answer := fullReducedCharged root (normalized.1.toInstance index D.order)
  match answer.1 with
  | none => (none,normalized.2+answer.2+3)
  | some p =>
    let reconstructed := switchFlipsCharged D (fun v => (p.1 v,20*n+20)) p.2
    (some (p.1,reconstructed.1),normalized.2+answer.2+reconstructed.2+5)

theorem full_original_charged_value (root : Fin n) (D : OriginalInstance (Fin n) E)
    (index : E ≃ Fin m) :
    (fullOriginalCharged root D index).1 = fullOriginalSolve root D := by
  unfold fullOriginalCharged
  dsimp only
  rw [full_reduced_charged_value,normalize_table_charged_value]
  cases h : fullReducedSolve root (reduced D) with
  | none => simp [fullOriginalSolve,h]
  | some p => simp [fullOriginalSolve,h,switch_flips_charged_value]

/-- The original two-cost reconstruction changes only the selected edge set.
Its returned shore retains the explicit cached-tree query witness and budget. -/
theorem full_original_charged_output_source (root : Fin n)
    (D : OriginalInstance (Fin n) E) (index : E ≃ Fin m)
    (p : Shore n × Finset E) (hp : (fullOriginalCharged root D index).1=some p) :
    let D' := (normalizeTableCharged D index).1.toInstance index D.order
    let T := fullTreeCharged root (baseEdges D')
    let B := basisOfTree root T.value (full_charged_tree_basis root (baseEdges D'))
    ∃ i : Fin T.value.edges.length, B.shore i=p.1 ∧
      ∀ v,(treeQueryCharged root T i v).2 ≤ 20*n+20 := by
  unfold fullOriginalCharged at hp
  dsimp only at hp ⊢
  split at hp
  · contradiction
  · rename_i q hq
    have hshore : q.1=p.1 := by
      have hpair := Option.some.inj hp
      have hx := congrArg (fun z : Shore n × Finset E => z.1) hpair
      exact hx
    obtain ⟨i,hi,hb⟩ := full_reduced_charged_output_source root
      ((normalizeTableCharged D index).1.toInstance index D.order) q hq
    exact ⟨i,hi.trans hshore,hb⟩

theorem full_original_charged_polynomial (root : Fin n)
    (D : OriginalInstance (Fin n) E) (index : E ≃ Fin m) :
    (fullOriginalCharged root D index).2 ≤ 100000*n*n*(m+n)^2 := by
  have hn : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le root.val) root.isLt
  have hc : Fintype.card E=m := by simpa using Fintype.card_congr index
  have hnrm := normalize_table_charged_bound D index
  have hsolve := full_reduced_charged_polynomial root
    ((normalizeTableCharged D index).1.toInstance index D.order)
  rw [hc] at hsolve
  have hbase : 1≤m+n := by omega
  have hL : 1≤(m+n)^2 := by
    simpa only [Nat.one_mul,Nat.pow_two] using Nat.mul_le_mul hbase hbase
  have hn2 : n*n≤(m+n)^2 := by
    simpa only [Nat.pow_two] using Nat.mul_le_mul (show n≤m+n by omega) (show n≤m+n by omega)
  have hm2 : m*m≤(m+n)^2 := by
    simpa only [Nat.pow_two] using Nat.mul_le_mul (show m≤m+n by omega) (show m≤m+n by omega)
  have hmn : m*n≤(m+n)^2 := by
    simpa only [Nat.pow_two] using Nat.mul_le_mul (show m≤m+n by omega) (show n≤m+n by omega)
  have hm : m≤(m+n)^2 := by nlinarith
  have hn' : n≤(m+n)^2 := by nlinarith
  have hs : (m+n)^2≤n*n*(m+n)^2 := by
    have hnn : 1≤n*n := by nlinarith
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((m+n)^2) hnn
  unfold fullOriginalCharged
  dsimp only
  split
  · nlinarith
  · rename_i p _
    have hr := switch_flips_charged_bound D (fun v => (p.1 v,20*n+20)) p.2
      (20*n+20) (by intros; rfl)
    rw [hc] at hr
    nlinarith

end Paper2Math.LRT.RAM
