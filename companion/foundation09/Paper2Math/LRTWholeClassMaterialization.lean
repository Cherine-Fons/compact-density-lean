import Paper2Math.LRTMaterialization
import Paper2Math.BlossomNewtonGraphCost

/-! Counted concrete input and output materialization for the compact LRT
oracle. Support list indexing is charged, all degrees and the root parity are
cached once, and the final shore/selection are stored Boolean arrays. -/
noncomputable section
open scoped BigOperators
namespace Paper2Math.LRTWholeClass.RAM
open Paper2 Paper2Math.LRT Paper2Math.LRT.RAM
open Paper2Math.BlossomGraphCost

@[simp] theorem vector_charged_get {α : Type} {k : Nat}
    (f : Fin k → α × Nat) (i : Nat) (hi : i<k) :
    (vectorCharged f).1[i] = (f ⟨i,hi⟩).1 := by
  simp [vectorCharged]

def degreeScan {n : Nat} (v : Fin n) : List (SupportEdge n) → Nat × Nat
  | [] => (0,1)
  | e::es =>
    let r := degreeScan v es
    ((if e.u=v ∨ e.v=v then e.multiplicity else 0)+r.1,r.2+12)

theorem degree_scan_value {n : Nat} (v : Fin n) (es : List (SupportEdge n)) :
    (degreeScan v es).1=vertexDegree es v := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [degreeScan,vertexDegree] at ih ⊢; exact ih

theorem degree_scan_operations {n : Nat} (v : Fin n) (es : List (SupportEdge n)) :
    (degreeScan v es).2=12*es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [degreeScan,ih]; omega

structure CachedInput {n : Nat} (G : CompactInstance n) where
  edges : Vector (SupportEdge n) G.support.length
  capacities : Vector Nat n
  degrees : Vector Nat n
  rootParity : ZMod 2

/-- List cell reads for support index i are charged explicitly. Capacity
coordinates are input-array reads; degree sums traverse the actual support. -/
def cacheInputs {n : Nat} (G : CompactInstance n) : CachedInput G × Nat :=
  let es := vectorCharged (fun i : Fin G.support.length => (WholeClass.edgeAt G i,2*i.val+3))
  let cs := vectorCharged (fun v : Fin n => (G.capacity v,1))
  let ds := vectorCharged (fun v : Fin n => degreeScan v G.support)
  let rp := sumCharged (fun v : Fin n => ((cs.1[v] : ZMod 2),5)) (List.finRange n)
  (⟨es.1,cs.1,ds.1,rp.1⟩,es.2+cs.2+ds.2+rp.2+2*n+12)

theorem cache_input_edge {n : Nat} (G : CompactInstance n) (i : Fin G.support.length) :
    (cacheInputs G).1.edges[i]=WholeClass.edgeAt G i := by
  simp [cacheInputs]

theorem cache_input_capacity {n : Nat} (G : CompactInstance n) (v : Fin n) :
    (cacheInputs G).1.capacities[v]=G.capacity v := by
  simp [cacheInputs]

theorem cache_input_degree {n : Nat} (G : CompactInstance n) (v : Fin n) :
    (cacheInputs G).1.degrees[v]=vertexDegree G.support v := by
  simp [cacheInputs,degree_scan_value]

theorem cache_input_root {n : Nat} (G : CompactInstance n) :
    (cacheInputs G).1.rootParity=∑ v,(G.capacity v : ZMod 2) := by
  simp [cacheInputs,sum_charged_value,List.finRange,
    List.map_ofFn,List.sum_ofFn]

@[simp] theorem cache_input_edge_get {n : Nat} (G : CompactInstance n)
    (i : Nat) (hi : i<G.support.length) :
    (cacheInputs G).1.edges[i]=WholeClass.edgeAt G ⟨i,hi⟩ := cache_input_edge G ⟨i,hi⟩

@[simp] theorem cache_input_capacity_get {n : Nat} (G : CompactInstance n)
    (v : Nat) (hv : v<n) :
    (cacheInputs G).1.capacities[v]=G.capacity ⟨v,hv⟩ := cache_input_capacity G ⟨v,hv⟩

@[simp] theorem cache_input_degree_get {n : Nat} (G : CompactInstance n)
    (v : Nat) (hv : v<n) :
    (cacheInputs G).1.degrees[v]=vertexDegree G.support ⟨v,hv⟩ := cache_input_degree G ⟨v,hv⟩

def inputBudget (n m : Nat) : Nat := 2*m*m+12*n*m+11*m+29*n+16

theorem cache_inputs_bound {n : Nat} (G : CompactInstance n) :
    (cacheInputs G).2 ≤ inputBudget n G.support.length := by
  have he := vector_charged_bound
    (fun i : Fin G.support.length => (WholeClass.edgeAt G i,2*i.val+3))
    (2*G.support.length+3) (by intro i; have := i.isLt; dsimp only; omega)
  have hc := vector_charged_bound (fun v : Fin n => (G.capacity v,1)) 1 (by intros; rfl)
  have hd := vector_charged_bound (fun v : Fin n => degreeScan v G.support)
    (12*G.support.length+1) (by intro v; rw [degree_scan_operations])
  have hr := sum_charged_bound
    (fun v : Fin n => (((vectorCharged (fun v : Fin n => (G.capacity v,1))).1[v] : ZMod 2),5))
    (List.finRange n) 5 (by intros; rfl)
  simp only [List.length_finRange] at hr
  unfold cacheInputs inputBudget
  dsimp only
  nlinarith

structure OriginalRow (N : Nat) where
  left : Fin N
  right : Fin N
  cost0 : Nat
  cost1 : Nat
  allowed : Bool

structure OriginalTable (N E : Nat) where
  edges : Vector (OriginalRow N) E
  terminals : Vector (ZMod 2) N

def OriginalTable.toInstance {N k : Nat} {E : Type}
    (T : OriginalTable N k) (index : E ≃ Fin k) : OriginalInstance (Fin N) E where
  order := ⟨k,index⟩
  left e := T.edges[index e].left
  right e := T.edges[index e].right
  cost0 e := T.edges[index e].cost0
  cost1 e := T.edges[index e].cost1
  allowed e := T.edges[index e].allowed
  terminal v := T.terminals[v]

def edgeIndex {n : Nat} (G : CompactInstance n) : Edge G ≃ Fin (G.support.length+n) :=
  finSumFinEquiv

def originalRowCharged {n : Nat} (G : CompactInstance n) (T : CachedInput G)
    (mu nu : Int) : Edge G → OriginalRow (n+1) × Nat
  | .inl i =>
    let e := T.edges[i]
    let c0 := (nu*(e.multiplicity:Int)).toNat
    let c1 := ((mu-nu)*(e.multiplicity:Int)).toNat
    let odd := decide (e.multiplicity%2=1)
    (⟨vertexEquiv n (some e.u),vertexEquiv n (some e.v),
      if odd then c0 else min c0 c1,if odd then c1 else 0,odd⟩,80)
  | .inr v =>
    (⟨vertexEquiv n (some v),vertexEquiv n none,
      (mu*(T.capacities[v]:Int)-nu*(T.degrees[v]:Int)).toNat,0,false⟩,60)

def originalTerminalCharged {n : Nat} (G : CompactInstance n) (T : CachedInput G)
    (v : Fin (n+1)) : ZMod 2 × Nat :=
  match (vertexEquiv n).symm v with
  | none => (T.rootParity,12)
  | some w => ((T.capacities[w]:ZMod 2),12)

def originalTableCharged {n : Nat} (G : CompactInstance n) (T : CachedInput G)
    (mu nu : Int) : OriginalTable (n+1) (G.support.length+n) × Nat :=
  let es := vectorCharged (fun i => originalRowCharged G T mu nu ((edgeIndex G).symm i))
  let ts := vectorCharged (originalTerminalCharged G T)
  (⟨es.1,ts.1⟩,es.2+ts.2+10)

theorem original_table_value {n : Nat} (G : CompactInstance n) (mu nu : Int) :
    (originalTableCharged G (cacheInputs G).1 mu nu).1.toInstance (edgeIndex G) =
      transportOriginal (vertexEquiv n) (model G mu nu) := by
  unfold originalTableCharged OriginalTable.toInstance
  dsimp only
  congr 1
  · funext e
    cases e <;> simp [originalRowCharged,model]
  · funext e
    cases e <;> simp [originalRowCharged,model]
  · funext e
    cases e <;> simp [originalRowCharged,model,oddEdge,cost0,cost1,
      WholeClass.clearedDegreeCost]
  · funext e
    cases e <;> simp [originalRowCharged,model,oddEdge,cost1]
  · funext e
    cases e <;> simp [originalRowCharged,model,oddEdge]
  · funext v
    simp only [vector_charged_value,originalTerminalCharged]
    cases hv : (vertexEquiv n).symm v <;>
      simp [model,cache_input_root]

def originalBudget (n m : Nat) : Nat := 88*(m+n)+20*(n+1)+12

theorem original_table_bound {n : Nat} (G : CompactInstance n) (T : CachedInput G)
    (mu nu : Int) :
    (originalTableCharged G T mu nu).2 ≤ originalBudget n G.support.length := by
  have he := vector_charged_bound
    (fun i => originalRowCharged G T mu nu ((edgeIndex G).symm i)) 80 (by
      intro i
      cases h : (edgeIndex G).symm i <;> simp [originalRowCharged])
  have ht := vector_charged_bound (originalTerminalCharged G T) 12 (by
    intro v
    unfold originalTerminalCharged
    split <;> rfl)
  unfold originalTableCharged originalBudget
  dsimp only
  omega

/-- Each lazy output-shore coordinate is evaluated once and then stored.
The final edge selections read only stored shore and support entries. -/
def packOutputCharged {n : Nat} (G : CompactInstance n) (T : CachedInput G)
    (mu nu : Int) (U : Shore (n+1)) (F : Finset (Edge G)) : PackedPair G × Nat :=
  let us := vectorCharged (fun v : Fin n => (U (vertexEquiv n (some v)),20*(n+1)+32))
  let fs := vectorCharged (fun i : Fin G.support.length =>
    let e := T.edges[i]
    let cross := xor us.1[e.u] us.1[e.v]
    let odd := decide (e.multiplicity%2=1)
    let cheap := decide (((mu-nu)*(e.multiplicity:Int)).toNat < (nu*(e.multiplicity:Int)).toNat)
    (cross && if odd then decide (Sum.inl i∈F) else cheap,3*F.card+70))
  ((us.1,fs.1),us.2+fs.2+10)

theorem pack_output_value {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Shore (n+1)) (F : Finset (Edge G)) :
    erasePair G (packOutputCharged G (cacheInputs G).1 mu nu U F).1 =
      reconstruction G mu nu (U ∘ vertexEquiv n) F := by
  apply Prod.ext
  · funext v
    simp [erasePair,packOutputCharged,reconstruction,project]
  · funext i
    simp [erasePair,packOutputCharged,reconstruction,project,edgeCrosses,oddEdge,cheap,cost0,cost1]

def outputBudget (n m : Nat) : Nat :=
  n*(20*(n+1)+40)+m*(3*(m+n)+78)+12

theorem pack_output_bound {n : Nat} (G : CompactInstance n) (T : CachedInput G)
    (mu nu : Int) (U : Shore (n+1)) (F : Finset (Edge G)) :
    (packOutputCharged G T mu nu U F).2 ≤ outputBudget n G.support.length := by
  have hu := vector_charged_bound
    (fun v : Fin n => (U (vertexEquiv n (some v)),20*(n+1)+32))
    (20*(n+1)+32) (by intros; rfl)
  let us := vectorCharged (fun v : Fin n => (U (vertexEquiv n (some v)),20*(n+1)+32))
  let f := fun i : Fin G.support.length =>
    (xor us.1[(T.edges[i]).u] us.1[(T.edges[i]).v] &&
      if decide ((T.edges[i]).multiplicity%2=1) then decide (Sum.inl i∈F)
      else decide (((mu-nu)*((T.edges[i]).multiplicity:Int)).toNat <
        (nu*((T.edges[i]).multiplicity:Int)).toNat),3*F.card+70)
  have hf := vector_charged_bound f (3*F.card+70) (by intros; rfl)
  have hcard : F.card ≤ G.support.length+n := by
    simpa only [Fintype.card_sum,Fintype.card_fin] using Finset.card_le_univ F
  change us.2+(vectorCharged f).2+10 ≤ _
  change us.2 ≤ _ at hu
  have hmul := Nat.mul_le_mul_left G.support.length (show 3*F.card+70+8 ≤
    3*(G.support.length+n)+78 by omega)
  unfold outputBudget
  nlinarith

/-- The uniform lazy-shore charge in `packOutputCharged` is justified for
every actual result by its originating fundamental-tree query. It is not a
constant-cost assumption about an arbitrary shore function. -/
theorem cached_answer_query_source {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (q : Shore (n+1) × Finset (Edge G))
    (hq : (fullOriginalCharged (vertexEquiv n none)
      ((originalTableCharged G (cacheInputs G).1 mu nu).1.toInstance (edgeIndex G))
      (edgeIndex G)).1=some q) :
    ∃ read : GomoryHu.ChargedShore (n+1),
      (∀ v,(read v).1=q.1 v) ∧ (∀ v,(read v).2≤20*(n+1)+20) := by
  let D := (originalTableCharged G (cacheInputs G).1 mu nu).1.toInstance (edgeIndex G)
  let D' := (normalizeTableCharged D (edgeIndex G)).1.toInstance (edgeIndex G) D.order
  let T := GomoryHu.fullTreeCharged (vertexEquiv n none) (baseEdges D')
  have hT := full_charged_tree_basis (vertexEquiv n none) (baseEdges D')
  obtain ⟨i,hi,hb⟩ := full_original_charged_output_source
    (vertexEquiv n none) D (edgeIndex G) q hq
  refine ⟨treeQueryCharged (vertexEquiv n none) T i,?_,hb⟩
  intro v
  have hv := tree_query_charged_value (vertexEquiv n none) T hT i v
  exact hv.trans (congrFun hi v)

def solveCounted {n : Nat} (G : CompactInstance n) (p : StoredParameter) :
    UnitCost.Counted (Option (PackedPair G)) :=
  let cached := cacheInputs G
  let original := originalTableCharged G cached.1 p.numerator p.denominator
  let answer := fullOriginalCharged (vertexEquiv n none)
    (original.1.toInstance (edgeIndex G)) (edgeIndex G)
  match answer.1 with
  | none => ⟨none,cached.2+original.2+answer.2+3⟩
  | some q =>
    let packed := packOutputCharged G cached.1 p.numerator p.denominator q.1 q.2
    ⟨some packed.1,cached.2+original.2+answer.2+packed.2+5⟩

theorem solve_counted_refines {n : Nat} (G : CompactInstance n) (p : StoredParameter) :
    (solveCounted G p).value.map (erasePair G) = solve G p.numerator p.denominator := by
  unfold solveCounted
  dsimp only
  rw [full_original_charged_value,original_table_value]
  cases h : fullOriginalSolve (vertexEquiv n none)
    (transportOriginal (vertexEquiv n) (model G p.numerator p.denominator)) with
  | none => simp [solve,relabeledSolve,h]
  | some q => simp [solve,relabeledSolve,h,pack_output_value]

def totalBudget (n m : Nat) : Nat :=
  inputBudget n m+originalBudget n m+
    100000*(n+1)*(n+1)*(m+n+(n+1))^2+outputBudget n m+5

theorem solve_counted_bound {n : Nat} (G : CompactInstance n) (p : StoredParameter) :
    (solveCounted G p).operations ≤ totalBudget n G.support.length := by
  have hi := cache_inputs_bound G
  have ht := original_table_bound G (cacheInputs G).1 p.numerator p.denominator
  have hs := full_original_charged_polynomial (vertexEquiv n none)
    ((originalTableCharged G (cacheInputs G).1 p.numerator p.denominator).1.toInstance (edgeIndex G))
    (edgeIndex G)
  unfold solveCounted
  dsimp only
  split
  · dsimp only
    unfold totalBudget
    omega
  · rename_i q _
    have hp := pack_output_bound G (cacheInputs G).1 p.numerator p.denominator q.1 q.2
    dsimp only
    unfold totalBudget
    omega

theorem small_budgets_polynomial (n m : Nat) (hm : 0<m) :
    inputBudget n m+originalBudget n m+outputBudget n m+5 ≤ 500*(m+n)^2 := by
  let L := (m+n)^2
  have hpos : 1≤m+n := by omega
  have h1 : 1≤L := by dsimp [L]; nlinarith
  have hm2 : m*m≤L := by
    dsimp [L]
    simpa only [Nat.pow_two] using Nat.mul_le_mul (show m≤m+n by omega) (show m≤m+n by omega)
  have hn2 : n*n≤L := by
    dsimp [L]
    simpa only [Nat.pow_two] using Nat.mul_le_mul (show n≤m+n by omega) (show n≤m+n by omega)
  have hmn : m*n≤L := by
    dsimp [L]
    simpa only [Nat.pow_two] using Nat.mul_le_mul (show m≤m+n by omega) (show n≤m+n by omega)
  have hm1 : m≤L := by dsimp [L]; nlinarith
  have hn1 : n≤L := by dsimp [L]; nlinarith
  unfold inputBudget originalBudget outputBudget
  change _ ≤500*L
  nlinarith

theorem total_budget_polynomial (n m : Nat) (hm : 0<m) :
    totalBudget n m ≤ 1000000*(n+1)^2*(m+n)^2 := by
  have hsmall := small_budgets_polynomial n m hm
  have hsum : m+n+(n+1) ≤ 3*(m+n) := by omega
  have hsq : (m+n+(n+1))^2 ≤ 9*(m+n)^2 := by nlinarith
  have hlarge := Nat.mul_le_mul_left (100000*(n+1)*(n+1)) hsq
  have heq : 100000*(n+1)*(n+1)*(9*(m+n)^2) = 900000*((n+1)^2*(m+n)^2) := by ring
  rw [heq] at hlarge
  have hw : (m+n)^2 ≤ (n+1)^2*(m+n)^2 := by
    exact Nat.le_mul_of_pos_left _ (by positivity)
  unfold totalBudget
  nlinarith

theorem solve_counted_operations {n : Nat} (G : CompactInstance n) (p : StoredParameter) :
    (solveCounted G p).operations ≤ 1000000*(n+1)^2*(G.support.length+n)^2 := by
  exact (solve_counted_bound G p).trans (total_budget_polynomial n G.support.length
    (List.length_pos_iff.mpr G.support_nonempty))

end Paper2Math.LRTWholeClass.RAM
