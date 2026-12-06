import Paper2Math.LRTSolver
import Paper2Math.GomoryHuCost
import Paper2.OracleSelectionCost

/-!
Counted LRT execution. Input edge and terminal data use the same scalar
array-access model as the flow implementation. Finite lists, parity sums,
crossing tests, fee selection, and final candidate selection are traversed
explicitly. The tree is built once and its stored fundamental shores are
queried with their proved lazy-pullback budgets.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math.LRT.RAM
open Paper2 Paper2.OracleRAM Paper2Math.GomoryHu

def sumCharged {α β : Type} [AddMonoid β] (f : α → β × Nat) : List α → β × Nat
  | [] => (0,1)
  | a::as => let x := f a; let r := sumCharged f as; (x.1+r.1,x.2+r.2+4)

theorem sum_charged_value {α β : Type} [AddMonoid β] (f : α → β × Nat) (xs : List α) :
    (sumCharged f xs).1 = (xs.map (fun a => (f a).1)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [sumCharged,ih]

theorem sum_charged_bound {α β : Type} [AddMonoid β] (f : α → β × Nat)
    (xs : List α) (q : Nat) (hq : ∀ a ∈ xs, (f a).2 ≤ q) :
    (sumCharged f xs).2 ≤ xs.length*(q+4)+1 := by
  induction xs with
  | nil => simp [sumCharged]
  | cons a as ih =>
    have ha := hq a (by simp)
    have ht := ih (fun b hb => hq b (by simp [hb]))
    simp only [sumCharged,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

variable {n : Nat} {E I : Type} [Fintype E] [Fintype I]

def parityCharged (D : ReducedInstance (Fin n) E) (U : ChargedShore n) : ZMod 2 × Nat :=
  let r := sumCharged (fun v => (D.terminal v * bit (U v).1,(U v).2+8)) (List.finRange n)
  (r.1,r.2+2*n+3)

omit [Fintype E] in
theorem parity_charged_value (D : ReducedInstance (Fin n) E) (U : ChargedShore n) :
    (parityCharged D U).1 = linearParity D.terminal (fun v => (U v).1) := by
  simp [parityCharged,sum_charged_value,linearParity,List.finRange,List.map_ofFn,List.sum_ofFn]

omit [Fintype E] in
theorem parity_charged_bound (D : ReducedInstance (Fin n) E) (U : ChargedShore n)
    (q : Nat) (hU : ∀ v,(U v).2 ≤ q) :
    (parityCharged D U).2 ≤ n*(q+14)+4 := by
  have h := sum_charged_bound
    (fun v => (D.terminal v * bit (U v).1,(U v).2+8))
    (List.finRange n) (q+8) (by intro v _; have := hU v; omega)
  simp only [List.length_finRange] at h
  unfold parityCharged
  dsimp only
  simp only [Nat.mul_add] at *
  omega

def eligibleCharged (D : ReducedInstance (Fin n) E) (U : ChargedShore n) : List E × Nat :=
  let r := filterCounted (fun e =>
    let a := U (D.left e); let b := U (D.right e)
    (D.allowed e && xor a.1 b.1,a.2+b.2+8)) D.order.items
  (r.1,r.2+2*Fintype.card E+3)

theorem eligible_charged_value (D : ReducedInstance (Fin n) E) (U : ChargedShore n) :
    (eligibleCharged D U).1 = eligible D (fun v => (U v).1) := by
  simp [eligibleCharged,filter_counted_value,eligible,crossing]

theorem eligible_charged_bound (D : ReducedInstance (Fin n) E) (U : ChargedShore n)
    (q : Nat) (hU : ∀ v,(U v).2 ≤ q) :
    (eligibleCharged D U).2 ≤ Fintype.card E*(2*q+14)+4 := by
  have h := filter_counted_bound (fun e =>
    (D.allowed e && xor (U (D.left e)).1 (U (D.right e)).1,
      (U (D.left e)).2+(U (D.right e)).2+8))
    D.order.items (2*q+8) (by
      intro e _
      have hl := hU (D.left e)
      have hr := hU (D.right e)
      omega)
  simp only [InputOrder.length_items] at h
  unfold eligibleCharged
  dsimp only
  simp only [Nat.mul_add] at *
  omega

def localSolveCharged (D : ReducedInstance (Fin n) E) (U : ChargedShore n) :
    Option (Finset E) × Nat :=
  let p := parityCharged D U
  if p.1 ≠ 0 then (some ∅,p.2+3) else
    let es := eligibleCharged D U
    let a := minimumCounted (fun e => ((D.fee e : Int),3)) es.1
    (a.1.map (fun e => {e}),p.2+es.2+a.2+4)

theorem local_solve_charged_value (D : ReducedInstance (Fin n) E) (U : ChargedShore n) :
    (localSolveCharged D U).1 = localSolve D (fun v => (U v).1) := by
  simp only [localSolveCharged,parity_charged_value,localSolve]
  split
  · rfl
  · simp only [minimum_counted_value,eligible_charged_value,gr_integer_argmin_eq]

def localBudget (n m q : Nat) := n*(q+14)+m*(2*q+26)+20

theorem local_solve_charged_bound (D : ReducedInstance (Fin n) E) (U : ChargedShore n)
    (q : Nat) (hU : ∀ v,(U v).2 ≤ q) :
    (localSolveCharged D U).2 ≤ localBudget n (Fintype.card E) q := by
  have hp := parity_charged_bound D U q hU
  have he := eligible_charged_bound D U q hU
  have ha := minimum_counted_bound (fun e => ((D.fee e : Int),3))
    (eligibleCharged D U).1 3 (by intros; omega)
  rw [eligible_charged_value] at ha
  have hl := eligible_length D (fun v => (U v).1)
  unfold localSolveCharged localBudget
  dsimp only
  split <;> dsimp only
  · omega
  · have hm := Nat.mul_le_mul_right 10 hl
    rw [eligible_charged_value]
    simp only [Nat.mul_add] at *
    omega

def scoreCharged (D : ReducedInstance (Fin n) E) (U : ChargedShore n) (F : Finset E) :
    Int × Nat :=
  let b := sumCharged (fun e =>
    let l := U (D.left e); let r := U (D.right e)
    ((if xor l.1 r.1 then D.weight e else 0),l.2+r.2+8)) D.order.items
  let f := sumCharged (fun e => (D.fee e,4)) F.toList
  ((b.1+f.1 : Nat),b.2+f.2+2*Fintype.card E+2*F.card+3)

theorem score_charged_value (D : ReducedInstance (Fin n) E) (U : ChargedShore n)
    (F : Finset E) : (scoreCharged D U F).1 =
      (blossomCost D (fun v => (U v).1) F : Int) := by
  simp [scoreCharged,sum_charged_value,blossomCost,baseCost,crossing]

def scoreBudget (m q : Nat) := m*(2*q+24)+10

theorem score_charged_bound (D : ReducedInstance (Fin n) E) (U : ChargedShore n)
    (F : Finset E) (q : Nat) (hU : ∀ v,(U v).2 ≤ q) :
    (scoreCharged D U F).2 ≤ scoreBudget (Fintype.card E) q := by
  have hb := sum_charged_bound (fun e =>
    ((if xor (U (D.left e)).1 (U (D.right e)).1 then D.weight e else 0),
      (U (D.left e)).2+(U (D.right e)).2+8)) D.order.items (2*q+8)
    (by intro e _; have := hU (D.left e); have := hU (D.right e); omega)
  have hf := sum_charged_bound (fun e => (D.fee e,4)) F.toList 4 (by intros; omega)
  simp only [InputOrder.length_items,Finset.length_toList] at hb hf
  have hc := Finset.card_le_univ F
  unfold scoreCharged scoreBudget
  dsimp only
  simp only [Nat.mul_add] at *
  omega

def solveBlossomCharged (D : ReducedInstance (Fin n) E) (B : CutBasis (Fin n) I)
    (query : I → ChargedShore n) (q : Nat) : Option (Shore n × Finset E) × Nat :=
  let cs := filterMapCounted (fun i =>
    let s := localSolveCharged D (query i)
    (s.1.map (fun F => (B.shore i,F)),s.2+3)) B.order.items
  let a := minimumCounted (fun p => scoreCharged D (fun v => (p.1 v,q)) p.2) cs.1
  (a.1,cs.2+a.2+2*Fintype.card I+5)

theorem solve_blossom_charged_value (D : ReducedInstance (Fin n) E)
    (B : CutBasis (Fin n) I) (query : I → ChargedShore n) (q : Nat)
    (hq : ∀ i v,(query i v).1=B.shore i v) :
    (solveBlossomCharged D B query q).1 = solveBlossom D B := by
  have hv (i : I) : (fun v => (query i v).1)=B.shore i := funext (hq i)
  simp only [solveBlossomCharged,minimum_counted_value,filter_map_counted_value,
    local_solve_charged_value,hv,score_charged_value,solveBlossom,scanCandidates,
    gr_integer_argmin_eq]

def scanBudget (n m k q : Nat) := k*(n*(q+14)+m*(6*q+74)+60)+10

theorem solve_blossom_charged_bound (D : ReducedInstance (Fin n) E)
    (B : CutBasis (Fin n) I) (query : I → ChargedShore n) (q : Nat)
    (hq : ∀ i v,(query i v).2 ≤ q) :
    (solveBlossomCharged D B query q).2 ≤ scanBudget n (Fintype.card E) (Fintype.card I) q := by
  let f := fun i =>
    let s := localSolveCharged D (query i)
    (s.1.map (fun F => (B.shore i,F)),s.2+3)
  let cs := filterMapCounted f B.order.items
  have hc := filter_map_counted_bound f B.order.items
    (localBudget n (Fintype.card E) q+3) (by
      intro i _
      have h := local_solve_charged_bound D (query i) q (hq i)
      change _+3 ≤ _
      omega)
  have hl : cs.1.length ≤ Fintype.card I := by
    rw [show cs=filterMapCounted f B.order.items from rfl,filter_map_counted_value]
    exact (List.length_filterMap_le _ _).trans (by simp)
  have ha := minimum_counted_bound
    (fun p => scoreCharged D (fun v => (p.1 v,q)) p.2) cs.1
    (scoreBudget (Fintype.card E) q) (by
      intro p _
      exact score_charged_bound D (fun v => (p.1 v,q)) p.2 q (by intros; rfl))
  have hm := Nat.mul_le_mul_right (2*scoreBudget (Fintype.card E) q+4) hl
  simp only [InputOrder.length_items] at hc
  change cs.2+(minimumCounted (fun p => scoreCharged D (fun v => (p.1 v,q)) p.2) cs.1).2+
    2*Fintype.card I+5 ≤ _
  change cs.2 ≤ _ at hc
  unfold scanBudget localBudget scoreBudget at *
  nlinarith

def basisOfTree (root : Fin n) (T : TreeData n)
    (hT : BasisSpec (List.finRange n) T) : CutBasis (Fin n) (Fin T.edges.length) where
  order := InputOrder.natural _
  root := root
  left i := T.edges[i].left
  right i := T.edges[i].right
  shore i v := xor (T.edges[i].shore v) (T.edges[i].shore root)
  expansion := by
    intro U v
    have h := hT.expand U v root
    rw [hT.project_fixed v (List.mem_finRange v),
      hT.project_fixed root (List.mem_finRange root)] at h
    have hb := congrArg bit h
    rw [bit_xor,GomoryHu.bit_expansion] at hb
    exact hb

def treeQueryCharged (root : Fin n) (T : ChargedTree n)
    (i : Fin T.value.edges.length) : ChargedShore n :=
  let j : Fin T.edges.length := ⟨i.val, by
    simpa only [ChargedTree.value,List.length_map] using i.isLt⟩
  let e := T.edges[j]
  fun v => let a := e.shore v; let b := e.shore root
    (xor a.1 b.1,3*(i.val+1)+a.2+b.2+3)

theorem tree_query_charged_value (root : Fin n) (T : ChargedTree n)
    (hT : BasisSpec (List.finRange n) T.value) (i : Fin T.value.edges.length) (v : Fin n) :
    (treeQueryCharged root T i v).1 = (basisOfTree root T.value hT).shore i v := by
  simp [treeQueryCharged,basisOfTree,ChargedTree.value,ChargedEdge.value]

theorem tree_query_charged_bound (root : Fin n) (T : ChargedTree n)
    (q : Nat) (hq : QueryBound T q) (i : Fin T.value.edges.length) (v : Fin n) :
    (treeQueryCharged root T i v).2 ≤ 3*T.edges.length+2*q+3 := by
  let j : Fin T.edges.length := ⟨i.val,by
    simpa only [ChargedTree.value,List.length_map] using i.isLt⟩
  have he : T.edges[j] ∈ T.edges := List.getElem_mem _
  have ha := hq.2 _ he v
  have hb := hq.2 _ he root
  have hi : i.val < T.edges.length := j.isLt
  change 3*(i.val+1)+(T.edges[j].shore v).2+(T.edges[j].shore root).2+3 ≤ _
  omega

theorem full_charged_tree_basis (root : Fin n) (es : Graph n) :
    BasisSpec (List.finRange n) (fullTreeCharged root es).value := by
  rw [full_tree_charged_value]
  exact (full_tree_certificate executableCutEngine root es).1

theorem full_tree_query_charged_bound (root : Fin n) (es : Graph n)
    (i : Fin (fullTreeCharged root es).value.edges.length) (v : Fin n) :
    (treeQueryCharged root (fullTreeCharged root es) i v).2 ≤ 20*n+20 := by
  have h := tree_query_charged_bound root (fullTreeCharged root es) (8*n+3)
    (full_tree_charged_queries root es) i v
  have he := full_tree_edge_count executableCutEngine root es
  rw [← full_tree_charged_value] at he
  simp only [ChargedTree.value,List.length_map] at he
  omega

/-- `T` is a single cached tree value. All basis fields and queries refer to
that value, so the N-1 ordinary flow calls are not repeated by the scan.
The final setup envelope includes both base-edge enumeration and record
construction, plus the initial terminal list supplied to the tree. -/
def fullReducedCharged (root : Fin n) (D : ReducedInstance (Fin n) E) :
    Option (Shore n × Finset E) × Nat :=
  let T := fullTreeCharged root (baseEdges D)
  let B := basisOfTree root T.value (full_charged_tree_basis root (baseEdges D))
  let a := solveBlossomCharged D B (treeQueryCharged root T) (20*n+20)
  (a.1,T.operations+a.2+40*Fintype.card E+20*n+100)

theorem full_reduced_charged_value (root : Fin n) (D : ReducedInstance (Fin n) E) :
    (fullReducedCharged root D).1 = fullReducedSolve root D := by
  unfold fullReducedCharged
  dsimp only
  rw [solve_blossom_charged_value D _ _ _ (tree_query_charged_value root _ _)]
  have hcast : ∀ (T : TreeData n) (hT : BasisSpec (List.finRange n) T),
      T = fullTree executableCutEngine root (baseEdges D) →
      solveBlossom D (basisOfTree root T hT) = fullReducedSolve root D := by
    intro T hT heq
    subst T
    rfl
  exact hcast _ _ (full_tree_charged_value root (baseEdges D))

/-- Every returned shore is one of the stored, charged fundamental queries.
This discharges the provenance needed when the final argmin uses the uniform
query upper charge rather than retaining its original index. -/
theorem full_reduced_charged_output_source (root : Fin n)
    (D : ReducedInstance (Fin n) E) (p : Shore n × Finset E)
    (hp : (fullReducedCharged root D).1 = some p) :
    let T := fullTreeCharged root (baseEdges D)
    let B := basisOfTree root T.value (full_charged_tree_basis root (baseEdges D))
    ∃ i : Fin T.value.edges.length, B.shore i=p.1 ∧
      ∀ v,(treeQueryCharged root T i v).2 ≤ 20*n+20 := by
  dsimp only
  unfold fullReducedCharged at hp
  dsimp only at hp
  rw [solve_blossom_charged_value D _ _ _ (tree_query_charged_value root _ _)] at hp
  obtain ⟨i,_,he⟩ := (scan_candidate_iff D _ p).mp (GR.integer_argmin_mem _ _ p hp)
  exact ⟨i,he,full_tree_query_charged_bound root (baseEdges D) i⟩

theorem scan_budget_polynomial (n m k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    scanBudget n m k (20*n+20) ≤ 1000*n*n*(m+n)^2 := by
  let L := (m+n)^2
  have hn2 : n*n ≤ L := by
    dsimp [L]
    simpa only [Nat.pow_two] using Nat.mul_le_mul (show n ≤ m+n by omega) (show n ≤ m+n by omega)
  have hnm : n*m ≤ L := by
    dsimp [L]
    simpa only [Nat.pow_two] using Nat.mul_le_mul (show n ≤ m+n by omega) (show m ≤ m+n by omega)
  have hm : m ≤ L := by dsimp [L]; nlinarith
  have hn1 : n ≤ L := by dsimp [L]; nlinarith
  have h1 : 1 ≤ L := by dsimp [L]; nlinarith
  have hlocal : n*(20*n+20+14)+m*(6*(20*n+20)+74)+60 ≤ 500*L := by
    nlinarith
  have hmul := Nat.mul_le_mul hk hlocal
  have hnn : n ≤ n*n := by nlinarith
  have hh := Nat.mul_le_mul_right L hnn
  have hpos : 1 ≤ n*L := by nlinarith
  unfold scanBudget
  change _ ≤ 1000*n*n*L
  nlinarith

theorem full_reduced_charged_polynomial (root : Fin n)
    (D : ReducedInstance (Fin n) E) :
    (fullReducedCharged root D).2 ≤ 50000*n*n*(Fintype.card E+n)^2 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le root.val) root.isLt
  let T := fullTreeCharged root (baseEdges D)
  let B := basisOfTree root T.value (full_charged_tree_basis root (baseEdges D))
  have ht := full_tree_charged_polynomial root (baseEdges D)
  rw [base_edges_length] at ht
  have hs := solve_blossom_charged_bound D B (treeQueryCharged root T) (20*n+20)
    (full_tree_query_charged_bound root (baseEdges D))
  have he : T.value.edges.length = n-1 := by
    rw [show T=fullTreeCharged root (baseEdges D) from rfl,full_tree_charged_value,
      full_tree_edge_count]
  simp only [Fintype.card_fin] at hs
  have hb := scan_budget_polynomial n (Fintype.card E) T.value.edges.length hn (by rw [he]; omega)
  have hscan := hs.trans hb
  have hbase : 1 ≤ Fintype.card E+n := by omega
  have hunit : 1 ≤ (Fintype.card E+n)^2 := by
    simpa only [Nat.one_mul, Nat.pow_two] using Nat.mul_le_mul hbase hbase
  have hm : Fintype.card E ≤ (Fintype.card E+n)^2 := by nlinarith
  have hn' : n ≤ n*n := by nlinarith
  have hnn : 1 ≤ n*n := by nlinarith
  have hscale := Nat.mul_le_mul_left (n*n) hunit
  have hscale' := Nat.mul_le_mul_right ((Fintype.card E+n)^2) hnn
  change T.operations+(solveBlossomCharged D B (treeQueryCharged root T) (20*n+20)).2+
    40*Fintype.card E+20*n+100 ≤ _
  change T.operations ≤ _ at ht
  nlinarith

end Paper2Math.LRT.RAM
