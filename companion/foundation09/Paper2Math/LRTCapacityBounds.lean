import Paper2Math.LRTSolver
import Paper2Math.LRTWholeClassModel
import Paper2Math.LRTTransport
import Paper2.ConstructionArithmeticBounds
import Paper2.FlowStateBitBounds
import Paper2.FlowRuntimeBounds

/-!
Finite-capacity bounds for the actual cut-tree recursion. Contraction changes
endpoints only, so every ordinary flow input has the original capacity mass.
The blossom graph uses finite nonnegative integers; forbidden choices remain
Boolean flags. The bounds include pre-cancellation products and accepted flow
prefixes, and are separate from the outer parameter-length recurrence.
-/
noncomputable section
open scoped BigOperators

namespace Paper2Math.GomoryHu
open Paper2 Paper2.GR

def flowGraphs (engine : LeastCutEngine) {n : Nat} (es : Graph n)
    (R : List (Fin n)) : Nat → List (Graph n)
  | 0 => []
  | fuel + 1 =>
    match R with
    | [] => []
    | [_] => []
    | s :: t :: rs =>
      let W := ordinaryCut engine es s t
      es :: (flowGraphs engine (contractGraph es W t) ((s :: t :: rs).filter W) fuel ++
        flowGraphs engine (contractGraph es (complement W) s)
          ((s :: t :: rs).filter (complement W)) fuel)

theorem contract_capacity_mass {n : Nat} (es : Graph n) (W : Shore n) (v : Fin n) :
    Cut.capacityMass (contractGraph es W v) = Cut.capacityMass es := by
  exact Cut.capacity_mass_map _ _

theorem flow_graphs_mass {n : Nat} (engine : LeastCutEngine) (es : Graph n)
    (R : List (Fin n)) (fuel : Nat) (g : Graph n)
    (hg : g ∈ flowGraphs engine es R fuel) :
    Cut.capacityMass g = Cut.capacityMass es ∧ g.length = es.length := by
  induction fuel generalizing es R with
  | zero => simp [flowGraphs] at hg
  | succ fuel ih =>
    cases R with
    | nil => simp [flowGraphs] at hg
    | cons s R =>
      cases R with
      | nil => simp [flowGraphs] at hg
      | cons t rs =>
        simp only [flowGraphs, List.mem_cons, List.mem_append] at hg
        rcases hg with rfl | hg | hg
        · exact ⟨rfl,rfl⟩
        · obtain ⟨hm,hl⟩ := ih _ _ hg
          rw [contract_capacity_mass] at hm
          rw [contract_graph_edge_count] at hl
          exact ⟨hm,hl⟩
        · obtain ⟨hm,hl⟩ := ih _ _ hg
          rw [contract_capacity_mass] at hm
          rw [contract_graph_edge_count] at hl
          exact ⟨hm,hl⟩

theorem flow_graphs_length {n : Nat} (engine : LeastCutEngine) (root : Fin n)
    (es : Graph n) (R : List (Fin n)) (fuel : Nat) :
    (flowGraphs engine es R fuel).length = (buildTree engine root es R fuel).calls := by
  induction fuel generalizing root es R with
  | zero => rfl
  | succ fuel ih =>
    cases R with
    | nil => rfl
    | cons s R =>
      cases R with
      | nil => rfl
      | cons t rs =>
        simp only [flowGraphs, buildTree, mergeData, List.length_cons, List.length_append]
        rw [ih s, ih t]
        omega

theorem actual_flow_graph_count {n : Nat} (root : Fin n) (es : Graph n) :
    (flowGraphs executableCutEngine es (List.finRange n) n).length = n-1 := by
  rw [flow_graphs_length _ root]
  exact full_tree_call_count _ _ _

/-- Every actual ordinary query inherits exactly the original finite capacity
sum, even if contractions create loops and zero-capacity records. -/
theorem actual_flow_capacity_sum {n : Nat} (engine : LeastCutEngine) (es : Graph n)
    (R : List (Fin n)) (fuel : Nat) (g : Graph n)
    (hg : g ∈ flowGraphs engine es R fuel) :
    Flow.capacitySum (Cut.directedImage g) = 2*Cut.capacityMass es := by
  rw [Cut.directed_image_capacity_sum, (flow_graphs_mass engine es R fuel g hg).1]

end Paper2Math.GomoryHu

namespace Paper2Math.LRTWholeClass
open Paper2 Paper2.WholeClass Paper2Math.LRT

theorem cost0_parameter_bound {n : Nat} (G : CompactInstance n) (p : StoredParameter)
    (i : Fin G.support.length) :
    cost0 G p.denominator i ≤ parameterHeight p * totalMultiplicity G.support := by
  have hi := support_multiplicity_le_total G.support (edgeAt G i) (List.getElem_mem _)
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  change p.denominator * (edgeAt G i).multiplicity ≤ _
  exact Nat.mul_le_mul hd hi

theorem cost1_parameter_bound {n : Nat} (G : CompactInstance n) (p : StoredParameter)
    (i : Fin G.support.length) :
    cost1 G p.numerator p.denominator i ≤
      2 * parameterHeight p * totalMultiplicity G.support := by
  have hi := support_multiplicity_le_total G.support (edgeAt G i) (List.getElem_mem _)
  have hn : p.numerator.natAbs ≤ parameterHeight p := by unfold parameterHeight; omega
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  have ha := Int.natAbs_sub_le p.numerator (p.denominator : Int)
  have hab : (p.numerator - (p.denominator : Int)).natAbs ≤ 2*parameterHeight p := by
    simp only [Int.natAbs_natCast] at ha
    omega
  have hm := Nat.mul_le_mul hab hi
  have hprod : ((p.numerator - (p.denominator : Int)) *
      ((edgeAt G i).multiplicity : Int)).natAbs ≤
      2 * parameterHeight p * totalMultiplicity G.support := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using hm
  unfold cost1
  omega

theorem degree_cost_parameter_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (v : Fin n) :
    (clearedDegreeCost G p.numerator p.denominator v).natAbs ≤
      2 * parameterHeight p * totalMultiplicity G.support := by
  have hf := (active_input_scalar_bounds G ha).2.1 v
  have hv := vertex_degree_le_total G.support v
  have hn : p.numerator.natAbs ≤ parameterHeight p := by unfold parameterHeight; omega
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  have hb := Int.natAbs_sub_le
    (p.numerator*(G.capacity v : Int)) ((p.denominator : Int)*(vertexDegree G.support v : Int))
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hb
  have hm := Nat.mul_le_mul hn hf.2
  have hm' := Nat.mul_le_mul hd hv
  unfold clearedDegreeCost
  nlinarith

theorem model_costs_parameter_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (e : Edge G) :
    (model G p.numerator p.denominator).cost0 e ≤
      2 * parameterHeight p * totalMultiplicity G.support ∧
    (model G p.numerator p.denominator).cost1 e ≤
      2 * parameterHeight p * totalMultiplicity G.support := by
  cases e with
  | inl i =>
    have h0 := cost0_parameter_bound G p i
    have h1 := cost1_parameter_bound G p i
    cases ho : oddEdge G i <;> simp only [model,ho,Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨le_trans (Nat.min_le_left _ _) (by nlinarith), Nat.zero_le _⟩
    · exact ⟨by nlinarith,h1⟩
  | inr v =>
    have hv := degree_cost_parameter_bound G ha p v
    change (clearedDegreeCost G p.numerator p.denominator v).toNat ≤ _ ∧ 0 ≤ _
    exact ⟨by omega,Nat.zero_le _⟩

end Paper2Math.LRTWholeClass

namespace Paper2Math.LRT
open Paper2

theorem reduced_weight_le_bound {V E : Type} [Fintype E] [DecidableEq E]
    [DecidableEq V] (D : OriginalInstance V E) (C : Nat)
    (hc : ∀ e, D.cost0 e ≤ C ∧ D.cost1 e ≤ C) (e : E) :
    (reduced D).weight e ≤ C := by
  change (if baseline D e then D.cost1 e else D.cost0 e) ≤ C
  split
  · exact (hc e).2
  · exact (hc e).1

theorem base_edges_capacity_mass {n : Nat} {E : Type} [Fintype E]
    (D : ReducedInstance (Fin n) E) :
    Cut.capacityMass (baseEdges D) = ∑ e, D.weight e := by
  simp [Cut.capacityMass,baseEdges,List.map_map,Function.comp_def]

theorem base_edges_capacity_bound {n : Nat} {E : Type} [Fintype E]
    (D : ReducedInstance (Fin n) E) (C : Nat) (hc : ∀ e, D.weight e ≤ C) :
    Cut.capacityMass (baseEdges D) ≤ Fintype.card E * C := by
  rw [base_edges_capacity_mass]
  calc
    (∑ e, D.weight e) ≤ ∑ _ : E, C := Finset.sum_le_sum (fun e _ => hc e)
    _ = _ := by simp

theorem reduced_fee_le_bound {V E : Type} [Fintype E] [DecidableEq E]
    [DecidableEq V] (D : OriginalInstance V E) (C : Nat)
    (hc : ∀ e, D.cost0 e ≤ C ∧ D.cost1 e ≤ C) (e : E) :
    (reduced D).fee e ≤ C := by
  have hh := hc e
  change (if baseline D e then D.cost0 e-D.cost1 e else D.cost1 e-D.cost0 e) ≤ C
  split <;> omega

theorem original_cost_le_bound {V E : Type} [Fintype E] [DecidableEq E]
    [DecidableEq V] (D : OriginalInstance V E) (C : Nat)
    (hc : ∀ e, D.cost0 e ≤ C ∧ D.cost1 e ≤ C) (U : V → Bool) (F : Finset E) :
    originalCost D U F ≤ Fintype.card E*C := by
  unfold originalCost
  calc
    _ ≤ ∑ _ : E, C := by
      apply Finset.sum_le_sum
      intro e _
      split
      · split
        · exact (hc e).2
        · exact (hc e).1
      · exact Nat.zero_le _
    _ = _ := by simp

theorem reduced_blossom_cost_le_bound {V E : Type} [Fintype E] [DecidableEq E]
    [DecidableEq V] (D : OriginalInstance V E) (C : Nat)
    (hc : ∀ e, D.cost0 e ≤ C ∧ D.cost1 e ≤ C) (U : V → Bool) (F : Finset E) :
    blossomCost (reduced D) U F ≤ 2*Fintype.card E*C := by
  have hb : baseCost (reduced D) U ≤ Fintype.card E*C := by
    unfold baseCost
    calc
      _ ≤ ∑ _ : E, C := by
        apply Finset.sum_le_sum
        intro e _
        split
        · exact reduced_weight_le_bound D C hc e
        · exact Nat.zero_le _
      _ = _ := by simp
  have hf : (∑ e ∈ F, (reduced D).fee e) ≤ Fintype.card E*C := by
    calc
      _ ≤ ∑ e : E, (reduced D).fee e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (by intros; exact Nat.zero_le _)
      _ ≤ ∑ _ : E, C := Finset.sum_le_sum (fun e _ => reduced_fee_le_bound D C hc e)
      _ = _ := by simp
  unfold blossomCost
  nlinarith

theorem natural_scan_prefix_bound (xs : List Nat) (C : Nat) (hc : xs.sum ≤ C) (k : Nat) :
    (xs.take k).sum ≤ C :=
  (natural_prefix_sum_le xs k).trans hc

/-- A uniform budget for finite arc capacities, intermediate augmentations,
residual recovery, and sentinels. -/
def integerBudget (E Q H : Nat) : Nat := 8*(E+1)*(Q+1)*H

theorem integer_budget_power (E Q H L : Nat) (hH : H ≤ 2^L) :
    integerBudget E Q H ≤ 2^(L+(E+1).log2+(Q+1).log2+5) := by
  have he : E+1 ≤ 2^((E+1).log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have hq : Q+1 ≤ 2^((Q+1).log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 he) hq) hH
  have hid : 8*2^((E+1).log2+1)*2^((Q+1).log2+1)*2^L =
      2^(L+(E+1).log2+(Q+1).log2+5) := by
    have h8 : (8:Nat) = 2^3 := by decide
    rw [h8, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [hid] at hm
  exact hm

theorem integer_budget_bits (E Q H L : Nat) (hH : H ≤ 2^L)
    (z : Int) (hz : z.natAbs ≤ integerBudget E Q H) :
    signedBitLength z ≤ L+(E+1).log2+(Q+1).log2+7 := by
  have hp := integer_budget_power E Q H L hH
  have hb := signed_bits_of_natAbs_power_bound z _ (le_trans hz hp)
  omega

end Paper2Math.LRT

namespace Paper2Math.LRTWholeClass
open Paper2 Paper2.WholeClass Paper2Math.LRT Paper2Math.GomoryHu

theorem source_scalar_product_bound {n : Nat} (G : CompactInstance n) (p : StoredParameter)
    (q : Nat) (hq : q ≤ totalMultiplicity G.support) :
    (p.numerator*(q : Int)).natAbs ≤ parameterHeight p*totalMultiplicity G.support ∧
    ((p.denominator : Int)*(q : Int)).natAbs ≤ parameterHeight p*totalMultiplicity G.support := by
  have hn : p.numerator.natAbs ≤ parameterHeight p := by unfold parameterHeight; omega
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  exact ⟨Nat.mul_le_mul hn hq,Nat.mul_le_mul hd hq⟩

/-- Named unreduced arithmetic operands, before cancellation or natural casts. -/
theorem construction_products_bound {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (v : Fin n) (i : Fin G.support.length) :
    (p.numerator*(G.capacity v : Int)).natAbs ≤ parameterHeight p*totalMultiplicity G.support ∧
    ((p.denominator : Int)*(vertexDegree G.support v : Int)).natAbs ≤
      parameterHeight p*totalMultiplicity G.support ∧
    ((p.denominator : Int)*((edgeAt G i).multiplicity : Int)).natAbs ≤
      parameterHeight p*totalMultiplicity G.support ∧
    (p.numerator*((edgeAt G i).multiplicity : Int)).natAbs ≤
      parameterHeight p*totalMultiplicity G.support ∧
    (p.numerator-(p.denominator : Int)).natAbs ≤ 2*parameterHeight p ∧
    ((p.numerator-(p.denominator : Int))*((edgeAt G i).multiplicity : Int)).natAbs ≤
      2*parameterHeight p*totalMultiplicity G.support ∧
    (clearedDegreeCost G p.numerator p.denominator v).natAbs ≤
      2*parameterHeight p*totalMultiplicity G.support := by
  have hv := active_input_scalar_bounds G ha
  have he := support_multiplicity_le_total G.support (edgeAt G i) (List.getElem_mem _)
  have hF := source_scalar_product_bound G p (G.capacity v) (hv.2.1 v).2
  have hD := source_scalar_product_bound G p (vertexDegree G.support v) (hv.2.2 v)
  have hQ := source_scalar_product_bound G p (edgeAt G i).multiplicity he
  have hn : p.numerator.natAbs ≤ parameterHeight p := by unfold parameterHeight; omega
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  have hdiff : (p.numerator-(p.denominator : Int)).natAbs ≤ 2*parameterHeight p := by
    have hh := Int.natAbs_sub_le p.numerator (p.denominator : Int)
    simp only [Int.natAbs_natCast] at hh
    omega
  refine ⟨hF.1,hD.2,hQ.2,hQ.1,hdiff,?_,degree_cost_parameter_bound G ha p v⟩
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul hdiff he

theorem full_pair_residual_products {n : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (w : Pair G) (hw : OddPair G w) :
    (p.numerator*B G w).natAbs ≤ 3*parameterHeight p*totalMultiplicity G.support ∧
    ((p.denominator : Int)*A G w).natAbs ≤ 2*parameterHeight p*totalMultiplicity G.support ∧
    (p.numerator*B G w-(p.denominator : Int)*A G w).natAbs ≤
      5*parameterHeight p*totalMultiplicity G.support := by
  have hA := numerator_bound G w hw.2.1
  have hB0 := odd_denominator_nonnegative G w hw
  have hB : B G w ≤ 3*(totalMultiplicity G.support : Int) := by
    by_cases hz : B G w=0
    · rw [hz]; omega
    · have hh := (denominator_bound G ha w ⟨hw,by omega⟩).2
      omega
  have hn : p.numerator.natAbs ≤ parameterHeight p := by unfold parameterHeight; omega
  have hd : p.denominator ≤ parameterHeight p := by unfold parameterHeight; omega
  have hAn : (A G w).natAbs ≤ 2*totalMultiplicity G.support := by omega
  have hBn : (B G w).natAbs ≤ 3*totalMultiplicity G.support := by omega
  have hmu := Nat.mul_le_mul hn hBn
  have hnu := Nat.mul_le_mul hd hAn
  have hdiff := Int.natAbs_sub_le (p.numerator*B G w) ((p.denominator : Int)*A G w)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hdiff ⊢
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- This is the exact augmented graph after the fixed finite vertex relabeling
used by the actual solver. -/
def flowBase {n N : Nat} (G : CompactInstance n) (p : StoredParameter)
    (e : Vertex n ≃ Fin N) : Graph N :=
  baseEdges (reduced (transportOriginal e (model G p.numerator p.denominator)))

theorem flow_base_mass_bound {n N : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (e : Vertex n ≃ Fin N) :
    Cut.capacityMass (flowBase G p e) ≤
      (G.support.length+n)*(2*parameterHeight p*totalMultiplicity G.support) := by
  have h := base_edges_capacity_bound
    (reduced (transportOriginal e (model G p.numerator p.denominator)))
    (2*parameterHeight p*totalMultiplicity G.support)
    (reduced_weight_le_bound _ _ (model_costs_parameter_bound G ha p))
  simpa only [Fintype.card_sum,Fintype.card_fin,flowBase] using h

theorem actual_flow_sum_bound {n N : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (e : Vertex n ≃ Fin N) (g : Graph N)
    (hg : g ∈ flowGraphs executableCutEngine (flowBase G p e) (List.finRange N) N) :
    Flow.capacitySum (Cut.directedImage g) ≤
      4*(G.support.length+n)*parameterHeight p*totalMultiplicity G.support := by
  rw [actual_flow_capacity_sum _ _ _ _ _ hg]
  have h := Nat.mul_le_mul_left 2 (flow_base_mass_bound G ha p e)
  nlinarith

def finiteIntegerBudget {n : Nat} (G : CompactInstance n) (p : StoredParameter) : Nat :=
  integerBudget (G.support.length+n) (totalMultiplicity G.support) (parameterHeight p)

theorem actual_flow_budget {n N : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (e : Vertex n ≃ Fin N) (g : Graph N)
    (hg : g ∈ flowGraphs executableCutEngine (flowBase G p e) (List.finRange N) N) :
    2*Flow.capacitySum (Cut.directedImage g)+1 ≤ finiteIntegerBudget G p := by
  have hc := actual_flow_sum_bound G ha p e g hg
  have hH := parameter_height_positive p
  unfold finiteIntegerBudget integerBudget
  nlinarith

/-- Every accepted prefix of every actual ordinary cut query is covered.
No feasible-flow or capacity premise is supplied by the caller. -/
theorem actual_flow_prefix_bound {n N : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (e : Vertex n ≃ Fin N) (g : Graph N)
    (hg : g ∈ flowGraphs executableCutEngine (flowBase G p e) (List.finRange N) N)
    (s t : Fin N) (hst : s ≠ t) (k : Nat)
    (entries : List (Flow.Entry (Fin N))) (memory : Flow.QueueMachineMemory N)
    (hr : Flow.QueueFlowPrefix (Cut.directedImage g) s t k entries memory) :
    (∀ a ∈ entries, a.amount ≤ finiteIntegerBudget G p) ∧
    (∀ a ∈ Flow.residualArcs entries, a.capacity ≤ finiteIntegerBudget G p) ∧
    (Flow.divergence entries s).natAbs ≤ finiteIntegerBudget G p ∧
    Flow.capacitySum (Flow.network entries)+1 ≤ finiteIntegerBudget G p := by
  have hi := Flow.queue_flow_prefix_invariant (Cut.directedImage g) s t k entries memory hr
  have hn := Flow.augmenting_run_network s t (Flow.zeroFlow (Cut.directedImage g)) entries k hi.2.2.2
  rw [Flow.zero_flow_network] at hn
  have hc := actual_flow_budget G ha p e g hg
  have hmass : Flow.capacitySum (Flow.network entries) ≤ finiteIntegerBudget G p := by
    rw [hn]
    omega
  have hb := flow_and_residual_budget entries (finiteIntegerBudget G p) hmass
  have hcons := Flow.augmenting_run_conserved s t _ _ k
    (Flow.zero_flow_conserved (Cut.directedImage g) s t) hi.2.2.2
  have hv := Flow.flow_value_le_total entries s t hst hcons
  have hpos := Flow.augmenting_run_value_growth s t hst _ _ k hi.2.2.2
  rw [Flow.zero_flow_divergence] at hpos
  refine ⟨hb.1,hb.2,by omega,?_⟩
  rw [hn]
  omega

theorem actual_flow_augmentation_bound {n N : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (e : Vertex n ≃ Fin N) (g : Graph N)
    (hg : g ∈ flowGraphs executableCutEngine (flowBase G p e) (List.finRange N) N)
    (s t : Fin N) (hst : s ≠ t) (k : Nat)
    (entries : List (Flow.Entry (Fin N))) (memory : Flow.QueueMachineMemory N)
    (hr : Flow.QueueFlowPrefix (Cut.directedImage g) s t k entries memory)
    (path : List (Flow.Move entries)) (hpath : Flow.IndexedPath entries s path t)
    (a : Flow.Entry (Fin N)) (ha' : a ∈ entries) :
    Flow.bottleneck path ≤ finiteIntegerBudget G p ∧
    a.amount + Flow.bottleneck path ≤ finiteIntegerBudget G p ∧
    a.amount - Flow.bottleneck path ≤ finiteIntegerBudget G p ∧
    a.arc.capacity - a.amount ≤ finiteIntegerBudget G p := by
  have hi := Flow.queue_flow_prefix_invariant (Cut.directedImage g) s t k entries memory hr
  have hn := Flow.augmenting_run_network s t (Flow.zeroFlow (Cut.directedImage g)) entries k hi.2.2.2
  rw [Flow.zero_flow_network] at hn
  have hc := actual_flow_budget G ha p e g hg
  have hb := Flow.augmentation_intermediate_bound s t hst path hpath a ha'
  rw [hn] at hb
  omega

theorem actual_flow_prefix_bits {n N : Nat} (G : CompactInstance n) (ha : Active G)
    (p : StoredParameter) (L : Nat) (hL : parameterHeight p ≤ 2^L)
    (e : Vertex n ≃ Fin N) (g : Graph N)
    (hg : g ∈ flowGraphs executableCutEngine (flowBase G p e) (List.finRange N) N)
    (s t : Fin N) (hst : s ≠ t) (k : Nat)
    (entries : List (Flow.Entry (Fin N))) (memory : Flow.QueueMachineMemory N)
    (hr : Flow.QueueFlowPrefix (Cut.directedImage g) s t k entries memory) :
    (∀ a ∈ entries, signedBitLength (a.amount : Int) ≤
      L+(G.support.length+n+1).log2+(totalMultiplicity G.support+1).log2+7) ∧
    (∀ a ∈ Flow.residualArcs entries, signedBitLength (a.capacity : Int) ≤
      L+(G.support.length+n+1).log2+(totalMultiplicity G.support+1).log2+7) ∧
    signedBitLength (Flow.divergence entries s) ≤
      L+(G.support.length+n+1).log2+(totalMultiplicity G.support+1).log2+7 := by
  have hb := actual_flow_prefix_bound G ha p e g hg s t hst k entries memory hr
  refine ⟨?_,?_,?_⟩
  · intro a ha'
    exact integer_budget_bits _ _ _ _ hL _ (by simpa only [Int.natAbs_natCast,finiteIntegerBudget] using hb.1 a ha')
  · intro a ha'
    exact integer_budget_bits _ _ _ _ hL _ (by simpa only [Int.natAbs_natCast,finiteIntegerBudget] using hb.2.1 a ha')
  · exact integer_budget_bits _ _ _ _ hL _ hb.2.2.1

end Paper2Math.LRTWholeClass
