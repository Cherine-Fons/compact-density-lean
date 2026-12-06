import Paper2Math.GomoryHuConstruction
import Paper2.ExecutableResidualOracle
import Paper2.FlowEdmondsKarpCost

/-!
Counted execution of the actual cut-tree recursion. The ordinary cut calls
are the concrete FIFO flow implementation. Both projection queries and lazy
fundamental-shore pullbacks carry their traversed query charges. Edge/list
construction and traversal are charged at each actual recursion node; no
tree-construction complexity hypothesis is supplied.
-/
noncomputable section
namespace Paper2Math.GomoryHu
open Paper2 Paper2.GR

abbrev ChargedShore (n : Nat) := Fin n → Bool × Nat

structure ChargedEdge (n : Nat) where
  left : Fin n
  right : Fin n
  shore : ChargedShore n

def ChargedEdge.value {n : Nat} (e : ChargedEdge n) : TreeEdge n :=
  ⟨e.left, e.right, fun v => (e.shore v).1⟩

structure ChargedTree (n : Nat) where
  projection : Fin n → Fin n × Nat
  edges : List (ChargedEdge n)
  calls : Nat
  operations : Nat

def ChargedTree.value {n : Nat} (D : ChargedTree n) : TreeData n :=
  ⟨fun v => (D.projection v).1, D.edges.map ChargedEdge.value, D.calls⟩

def singleCharged {n : Nat} (r : Fin n) : ChargedTree n :=
  ⟨fun _ => (r, 1), [], 0, 2⟩

def pullChargedEdge {n : Nat} (W : ChargedShore n) (anchor : Fin n)
    (e : ChargedEdge n) : ChargedEdge n :=
  ⟨e.left, e.right, fun v =>
    let w := W v
    let x := e.shore (if w.1 then v else anchor)
    (x.1, w.2 + x.2 + 3)⟩

def complementCharged {n : Nat} (W : ChargedShore n) : ChargedShore n :=
  fun v => let w := W v; (!w.1, w.2 + 1)

def mergeCharged {n : Nat} (W : ChargedShore n) (s t : Fin n)
    (D₁ D₂ : ChargedTree n) : ChargedTree n :=
  let a := D₁.projection t
  let b := D₂.projection s
  ⟨(fun v =>
    let w := W v
    let p := if w.1 then D₁.projection v else D₂.projection v
    (p.1, w.2 + p.2 + 3)),
    D₁.edges.map (pullChargedEdge W t) ++
      (D₂.edges.map (pullChargedEdge (complementCharged W) s) ++
        [⟨a.1, b.1, W⟩]),
    1 + D₁.calls + D₂.calls,
    D₁.operations + D₂.operations + a.2 + b.2 +
      10 * (D₁.edges.length + D₂.edges.length) + 30⟩

theorem single_charged_value {n : Nat} (r : Fin n) :
    (singleCharged r).value = singleData r := rfl

theorem pull_charged_value {n : Nat} (W : ChargedShore n) (a : Fin n)
    (e : ChargedEdge n) :
    (pullChargedEdge W a e).value =
      pullEntry (fun v => (W v).1) a e.value := rfl

theorem merge_charged_value {n : Nat} (W : ChargedShore n) (s t : Fin n)
    (D₁ D₂ : ChargedTree n) :
    (mergeCharged W s t D₁ D₂).value =
      mergeData (fun v => (W v).1) s t D₁.value D₂.value := by
  cases D₁; cases D₂
  simp only [mergeCharged, ChargedTree.value, List.map_append, List.map_map,
    List.map_cons, List.map_nil, mergeData, bridgeEntry]
  congr 1
  funext v
  split <;> rfl

def QueryBound {n : Nat} (D : ChargedTree n) (q : Nat) : Prop :=
  (∀ v, (D.projection v).2 ≤ q) ∧
    ∀ e ∈ D.edges, ∀ v, (e.shore v).2 ≤ q

theorem merge_charged_queries {n : Nat} (W : Shore n) (s t : Fin n)
    (D₁ D₂ : ChargedTree n) (q : Nat) (hq : 3 ≤ q)
    (h₁ : QueryBound D₁ q) (h₂ : QueryBound D₂ q) :
    QueryBound (mergeCharged (fun v => (W v, 3)) s t D₁ D₂) (q + 7) := by
  constructor
  · intro v
    have hp₁ := h₁.1 v
    have hp₂ := h₂.1 v
    change 3 + (if W v then D₁.projection v else D₂.projection v).2 + 3 ≤ q+7
    cases W v <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  · intro e he v
    simp only [mergeCharged, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | rfl
    · have h := h₁.2 x hx (if W v then v else t)
      change 3 + (x.shore (if W v then v else t)).2 + 3 ≤ q+7
      omega
    · have h := h₂.2 x hx (if !(W v) then v else s)
      change (3+1) + (x.shore (if !(W v) then v else s)).2 + 3 ≤ q+7
      omega
    · change 3 ≤ q+7
      omega

/-- Array lookup of a freshly returned cut mask costs three model operations.
At a split the two edge maps, directed-image construction, the two terminal
filters, and record/control work are charged explicitly by their lengths. -/
def buildTreeCharged {n : Nat} (fallback : Fin n) (es : Graph n)
    (R : List (Fin n)) : Nat → ChargedTree n
  | 0 => singleCharged fallback
  | fuel + 1 =>
    match R with
    | [] => singleCharged fallback
    | [r] => singleCharged r
    | s :: t :: rs =>
      let W := ordinaryCut executableCutEngine es s t
      let D₁ := buildTreeCharged s (contractGraph es W t) ((s::t::rs).filter W) fuel
      let D₂ := buildTreeCharged t (contractGraph es (complement W) s)
        ((s::t::rs).filter (complement W)) fuel
      let joined := mergeCharged (fun v => (W v, 3)) s t D₁ D₂
      { joined with operations := joined.operations +
          Flow.edmondsKarpCharge (Cut.directedImage es) s t +
          40*es.length + 20*(s::t::rs).length + 40 }

theorem build_tree_charged_value {n : Nat} (fallback : Fin n) (es : Graph n)
    (R : List (Fin n)) (fuel : Nat) :
    (buildTreeCharged fallback es R fuel).value =
      buildTree executableCutEngine fallback es R fuel := by
  induction fuel generalizing fallback es R with
  | zero => rfl
  | succ fuel ih =>
    cases R with
    | nil => rfl
    | cons s R =>
      cases R with
      | nil => rfl
      | cons t rs =>
        simp only [buildTreeCharged, buildTree]
        change (mergeCharged _ s t _ _).value = _
        rw [merge_charged_value, ih, ih]

theorem build_tree_charged_queries {n : Nat} (fallback : Fin n) (es : Graph n)
    (R : List (Fin n)) (fuel : Nat) :
    QueryBound (buildTreeCharged fallback es R fuel) (8*fuel+3) := by
  induction fuel generalizing fallback es R with
  | zero =>
    exact ⟨fun _ => by simp [buildTreeCharged, singleCharged], by intro e he; cases he⟩
  | succ fuel ih =>
    cases R with
    | nil => exact ⟨fun _ => by simp [buildTreeCharged, singleCharged], by intro e he; cases he⟩
    | cons s R =>
      cases R with
      | nil => exact ⟨fun _ => by simp [buildTreeCharged, singleCharged], by intro e he; cases he⟩
      | cons t rs =>
        let W := ordinaryCut executableCutEngine es s t
        have h := merge_charged_queries W s t
          (buildTreeCharged s (contractGraph es W t) ((s::t::rs).filter W) fuel)
          (buildTreeCharged t (contractGraph es (complement W) s)
            ((s::t::rs).filter (complement W)) fuel)
          (8*fuel+3) (by omega) (ih _ _ _) (ih _ _ _)
        constructor
        · intro v
          have hv := h.1 v
          change _ ≤ 8*(fuel+1)+3
          exact Nat.le_trans hv (by omega)
        · intro e he v
          have hv := h.2 e he v
          exact Nat.le_trans hv (by omega)

def treeNodeBudget (n m : Nat) : Nat :=
  3240*(n+n*(2*m)*(2*m)) + 40*m + 50*n + 100

theorem tree_node_budget_positive (n m : Nat) : 2 ≤ treeNodeBudget n m := by
  unfold treeNodeBudget
  omega

theorem build_tree_charged_bound {n : Nat} (fallback : Fin n) (es : Graph n)
    (R : List (Fin n)) (fuel : Nat) (hnodup : R.Nodup) (hne : R ≠ [])
    (hsize : R.length ≤ fuel) (hlimit : fuel ≤ n) :
    (buildTreeCharged fallback es R fuel).operations + treeNodeBudget n es.length ≤
      2*R.length*treeNodeBudget n es.length := by
  induction fuel generalizing fallback es R with
  | zero => exact False.elim (hne (List.eq_nil_of_length_eq_zero (by omega)))
  | succ fuel ih =>
    cases R with
    | nil => exact False.elim (hne rfl)
    | cons s R =>
      cases R with
      | nil =>
        have h := tree_node_budget_positive n es.length
        change 2 + treeNodeBudget n es.length ≤ 2*1*treeNodeBudget n es.length
        omega
      | cons t rs =>
        have hst : s ≠ t := by
          intro he
          exact (List.nodup_cons.mp hnodup).1 (by simp [he])
        let W := ordinaryCut executableCutEngine es s t
        have hW : MinimumCut (cutValue es) s t W := ordinary_cut_correct executableCutEngine es s t hst
        let R₁ := (s::t::rs).filter W
        let R₂ := (s::t::rs).filter (complement W)
        have hs : s ∈ R₁ := by simp [R₁,W,hW.1]
        have ht : t ∈ R₂ := by simp [R₂,complement,hW.2.1]
        have hn₁ : R₁ ≠ [] := by intro he; simp [he] at hs
        have hn₂ : R₂ ≠ [] := by intro he; simp [he] at ht
        have hp₁ := List.length_pos_iff.mpr hn₁
        have hp₂ := List.length_pos_iff.mpr hn₂
        have hsum : R₁.length+R₂.length=(s::t::rs).length := filter_complement_length _ W
        have hf₁ : R₁.length ≤ fuel := by omega
        have hf₂ : R₂.length ≤ fuel := by omega
        have hd₁ := hnodup.filter W
        have hd₂ := hnodup.filter (complement W)
        let D₁ := buildTreeCharged s (contractGraph es W t) R₁ fuel
        let D₂ := buildTreeCharged t (contractGraph es (complement W) s) R₂ fuel
        have hb₁ := ih s (contractGraph es W t) R₁ hd₁ hn₁ hf₁ (by omega)
        have hb₂ := ih t (contractGraph es (complement W) s) R₂ hd₂ hn₂ hf₂ (by omega)
        rw [contract_graph_edge_count] at hb₁ hb₂
        have he₁ := (build_tree_certificate executableCutEngine s (contractGraph es W t)
          R₁ fuel hd₁ hn₁ hf₁).2.2.2
        have he₂ := (build_tree_certificate executableCutEngine t (contractGraph es (complement W) s)
          R₂ fuel hd₂ hn₂ hf₂).2.2.2
        rw [← build_tree_charged_value] at he₁ he₂
        simp only [ChargedTree.value, List.length_map] at he₁ he₂
        change D₁.edges.length+1=R₁.length at he₁
        change D₂.edges.length+1=R₂.length at he₂
        have hp := (build_tree_charged_queries s (contractGraph es W t) R₁ fuel).1 t
        have hq := (build_tree_charged_queries t (contractGraph es (complement W) s) R₂ fuel).1 s
        change (D₁.projection t).2 ≤ 8*fuel+3 at hp
        change (D₂.projection s).2 ≤ 8*fuel+3 at hq
        have hf := Flow.edmonds_karp_charge_polynomial (Cut.directedImage es) s t
        rw [Cut.directed_image_length] at hf
        change D₁.operations+D₂.operations+(D₁.projection t).2+(D₂.projection s).2+
          10*(D₁.edges.length+D₂.edges.length)+30+
          Flow.edmondsKarpCharge (Cut.directedImage es) s t+40*es.length+
          20*(s::t::rs).length+40+treeNodeBudget n es.length ≤ _
        change D₁.operations+treeNodeBudget n es.length ≤ 2*R₁.length*treeNodeBudget n es.length at hb₁
        change D₂.operations+treeNodeBudget n es.length ≤ 2*R₂.length*treeNodeBudget n es.length at hb₂
        have hnode : (D₁.projection t).2+(D₂.projection s).2+
            10*(D₁.edges.length+D₂.edges.length)+30+
            Flow.edmondsKarpCharge (Cut.directedImage es) s t+40*es.length+
            20*(s::t::rs).length+40 ≤ treeNodeBudget n es.length := by
          unfold treeNodeBudget
          omega
        have hadd := Nat.add_le_add hb₁ hb₂
        have heq : 2*R₁.length*treeNodeBudget n es.length+
            2*R₂.length*treeNodeBudget n es.length =
            2*(s::t::rs).length*treeNodeBudget n es.length := by
          rw [← Nat.add_mul, ← Nat.mul_add, hsum]
        rw [heq] at hadd
        omega

def fullTreeCharged {n : Nat} (root : Fin n) (es : Graph n) : ChargedTree n :=
  buildTreeCharged root es (List.finRange n) n

theorem full_tree_charged_value {n : Nat} (root : Fin n) (es : Graph n) :
    (fullTreeCharged root es).value = fullTree executableCutEngine root es :=
  build_tree_charged_value root es _ n

theorem full_tree_charged_queries {n : Nat} (root : Fin n) (es : Graph n) :
    QueryBound (fullTreeCharged root es) (8*n+3) :=
  build_tree_charged_queries root es _ n

theorem full_tree_charged_bound {n : Nat} (root : Fin n) (es : Graph n) :
    (fullTreeCharged root es).operations ≤ 2*n*treeNodeBudget n es.length := by
  have hne : List.finRange n ≠ [] := by
    intro he
    have h := List.mem_finRange root
    simp [he] at h
  have h := build_tree_charged_bound root es (List.finRange n) n
    (List.nodup_finRange n) hne (by simp) (by rfl)
  simp only [List.length_finRange] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

theorem tree_node_budget_polynomial (n m : Nat) (hn : 0 < n) :
    treeNodeBudget n m ≤ 20000*n*(m+n)^2 := by
  have hsq : m*m ≤ (m+n)^2 := by nlinarith
  have hone : 1 ≤ (m+n)^2 := by nlinarith
  have hmn : m ≤ (m+n)^2 := by nlinarith
  have hs := Nat.mul_le_mul_left n hsq
  have h1 := Nat.mul_le_mul_left n hone
  have hm := Nat.mul_le_mul_right ((m+n)^2) (show 1 ≤ n by omega)
  have hm' : m ≤ n*(m+n)^2 := le_trans hmn (by simpa using hm)
  unfold treeNodeBudget
  nlinarith

/-- The counted tree, including all non-flow work, has the required support
rate. The nonempty vertex universe follows from the explicit root. -/
theorem full_tree_charged_polynomial {n : Nat} (root : Fin n) (es : Graph n) :
    (fullTreeCharged root es).operations ≤ 40000*n*n*(es.length+n)^2 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le root.val) root.isLt
  have h := full_tree_charged_bound root es
  have hb := Nat.mul_le_mul_left (2*n) (tree_node_budget_polynomial n es.length hn)
  nlinarith

end Paper2Math.GomoryHu
