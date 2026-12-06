import Paper2Math.LRTWholeClassModel
import Paper2Math.LRTTransport

/-! Exact whole-class reconstruction for the compact blossom oracle. Even
edge multiplicities are fixed to a cheaper selection; odd edge multiplicities
carry the selectable parity bit. -/
noncomputable section
open scoped BigOperators Rat
namespace Paper2Math.LRTWholeClass
open Paper2 Paper2.WholeClass Paper2Math.LRT

theorem int_odd_iff_zmod (k : Int) : (k : ZMod 2) ≠ 0 ↔ k % 2 = 1 := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hn
    have hm : k % 2 ≠ 0 := fun he => hn (Int.dvd_of_emod_eq_zero he)
    omega
  · intro ho hd
    have hm := Int.emod_eq_zero_of_dvd hd
    omega

theorem multiplicity_parity {n : Nat} (G : CompactInstance n)
    (i : Fin G.support.length) :
    ((edgeAt G i).multiplicity : ZMod 2) = bit (oddEdge G i) := by
  rw [← ZMod.natCast_mod _ 2]
  have hm : (edgeAt G i).multiplicity % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (edgeAt G i).multiplicity % 2 with
  | zero => simp [bit, oddEdge, h]
  | succ k => have hk : k = 0 := by omega
              subst k
              simp [bit, oddEdge, h]

private theorem list_filter_sum {α R : Type} [AddCommMonoid R]
    (xs : List α) (p : α → Bool) (w : α → R) :
    ((xs.filter p).map w).sum = (xs.map fun x => if p x then w x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

theorem selected_q_sum {n : Nat} (G : CompactInstance n) (p : Pair G) :
    selectedQ G p = ∑ i, if p.2 i then (edgeAt G i).multiplicity else 0 := by
  rw [selectedQ, list_filter_sum]
  simp [List.finRange, List.map_ofFn, List.sum_ofFn]

theorem shore_capacity_sum {n : Nat} (G : CompactInstance n) (U : Shore n) :
    shoreCapacity G U = ∑ v, if U v then G.capacity v else 0 := by
  unfold shoreCapacity selectedVertices
  rw [list_filter_sum]
  simp [List.finRange, List.map_ofFn, List.sum_ofFn]

def reconstruction {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (F : Finset (Edge G)) : Pair G :=
  (project U, fun i => edgeCrosses (project U) (edgeAt G i) &&
    if oddEdge G i then decide (Sum.inl i ∈ F) else cheap G mu nu i)

theorem reconstruction_boundary {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (F : Finset (Edge G)) :
    BoundarySelected G (reconstruction G mu nu U F) := by
  intro i hi
  exact (Bool.and_eq_true_iff.mp hi).1

theorem terminal_parity {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (hr : U none = false) :
    linearParity (model G mu nu).terminal U = (shoreCapacity G (project U) : ZMod 2) := by
  rw [shore_capacity_sum]
  simp only [linearParity, Fintype.sum_option, model, hr, bit, Bool.false_eq_true,
    ↓reduceIte, mul_zero, zero_add, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases h : U (some v) <;> simp [project, h]

theorem selected_q_parity {n : Nat} (G : CompactInstance n) (p : Pair G) :
    (selectedQ G p : ZMod 2) = ∑ i, bit (p.2 i) * bit (oddEdge G i) := by
  rw [selected_q_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases p.2 i <;> simp [bit, multiplicity_parity]

theorem flip_card_sum {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (F : Finset (Edge G))
    (ha : AllowedFlips (reduced (model G mu nu)) U F) :
    (F.card : ZMod 2) = ∑ i : Fin G.support.length, bit (decide (Sum.inl i ∈ F)) := by
  rw [card_zmod_sum, Fintype.sum_sum_type]
  have hz : (∑ v : Fin n, bit (decide (Sum.inr v ∈ F))) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have hn : Sum.inr v ∉ F := by
      intro hm
      have h := (ha (.inr v) hm).1
      simp [reduced, model] at h
    simp [hn, bit]
  rw [hz, add_zero]

theorem reconstruction_q_parity {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (F : Finset (Edge G))
    (ha : AllowedFlips (reduced (model G mu nu)) U F) :
    (selectedQ G (reconstruction G mu nu U F) : ZMod 2) = (F.card : ZMod 2) := by
  rw [selected_q_parity, flip_card_sum G mu nu U F ha]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hf : Sum.inl i ∈ F
  · have hh := ha (.inl i) hf
    have ho : oddEdge G i = true := hh.1
    have hc : edgeCrosses (project U) (edgeAt G i) = true := hh.2
    simp [reconstruction, ho, hc, hf, bit]
  · cases ho : oddEdge G i <;> simp [reconstruction, ho, hf, bit]

theorem odd_pair_of_boundary_parity {n : Nat} (G : CompactInstance n) (p : Pair G)
    (hb : BoundarySelected G p)
    (ho : (shoreCapacity G p.1 : ZMod 2) + (selectedQ G p : ZMod 2) ≠ 0) : OddPair G p := by
  have hz : ((shoreCapacity G p.1 : Int) + (selectedQ G p : Int)) % 2 = 1 := by
    apply (int_odd_iff_zmod _).mp
    simpa only [Int.cast_add, Int.cast_natCast] using ho
  refine ⟨?_, hb, hz⟩
  by_contra hn
  have hempty : ∀ v, p.1 v = false := by
    intro v
    cases hv : p.1 v with
    | false => rfl
    | true => exact False.elim (hn ⟨v,hv⟩)
  have hf : ∀ i, p.2 i = false := by
    intro i
    cases hi : p.2 i with
    | false => rfl
    | true => have hc := hb i hi
              simp [edgeCrosses, hempty] at hc
  have hc0 : shoreCapacity G p.1 = 0 := by simp [shore_capacity_sum, hempty]
  have hf0 : selectedQ G p = 0 := by simp [selected_q_sum, hf]
  simp [hc0, hf0] at hz

theorem reconstruction_odd {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (F : Finset (Edge G)) (hr : U none = false)
    (hF : OriginalBlossom (model G mu nu) U F) :
    OddPair G (reconstruction G mu nu U F) := by
  apply odd_pair_of_boundary_parity G _ (reconstruction_boundary G mu nu U F)
  have h := hF.2
  rw [terminal_parity G mu nu U hr] at h
  change (shoreCapacity G (project U) : ZMod 2) +
    (selectedQ G (reconstruction G mu nu U F) : ZMod 2) ≠ 0
  rw [reconstruction_q_parity G mu nu U F hF.1]
  exact h

def encoding {n : Nat} (G : CompactInstance n) (p : Pair G) : Finset (Edge G) := by
  classical
  exact Finset.univ.filter (fun e => match e with
    | .inl i => oddEdge G i && p.2 i
    | .inr _ => false)

theorem encoding_allowed {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (p : Pair G) (hb : BoundarySelected G p) :
    AllowedFlips (reduced (model G mu nu)) (lift p.1) (encoding G p) := by
  intro e he
  cases e with
  | inl i =>
    have hh : oddEdge G i = true ∧ p.2 i = true := by simpa [encoding] using he
    exact ⟨hh.1, hb i hh.2⟩
  | inr v => simp [encoding] at he

theorem encoding_card_parity {n : Nat} (G : CompactInstance n) (p : Pair G) :
    ((encoding G p).card : ZMod 2) = (selectedQ G p : ZMod 2) := by
  rw [card_zmod_sum, Fintype.sum_sum_type, selected_q_parity]
  simp only [encoding, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Bool.false_eq_true, decide_false, bit, ↓reduceIte, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  cases oddEdge G i <;> cases p.2 i <;> simp

theorem encoding_blossom {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (p : Pair G) (hp : OddPair G p) :
    OriginalBlossom (model G mu nu) (lift p.1) (encoding G p) := by
  refine ⟨encoding_allowed G mu nu p hp.2.1, ?_⟩
  rw [terminal_parity G mu nu (lift p.1) rfl, project_lift, encoding_card_parity]
  have hh := (int_odd_iff_zmod _).mpr hp.2.2
  simpa only [Int.cast_add, Int.cast_natCast] using hh

def pairCost {n : Nat} (G : CompactInstance n) (mu nu : Int) (p : Pair G) : Nat :=
  (∑ v, if p.1 v then (clearedDegreeCost G mu nu v).toNat else 0) +
  ∑ i, if edgeCrosses p.1 (edgeAt G i) then
    (if p.2 i then cost1 G mu nu i else cost0 G nu i) else 0

theorem cheaper_cost (a b : Nat) : (if b < a then b else a) = min a b := by
  split <;> omega

theorem reconstruction_cost {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (U : Vertex n → Bool) (F : Finset (Edge G)) (hr : U none = false)
    (ha : AllowedFlips (reduced (model G mu nu)) U F) :
    originalCost (model G mu nu) U F = pairCost G mu nu (reconstruction G mu nu U F) := by
  rw [originalCost, Fintype.sum_sum_type, pairCost]
  conv_rhs => rw [Nat.add_comm]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    change (if edgeCrosses (project U) (edgeAt G i) then
      (if Sum.inl i ∈ F then (if oddEdge G i then cost1 G mu nu i else 0)
       else if oddEdge G i then cost0 G nu i else min (cost0 G nu i) (cost1 G mu nu i)) else 0) = _
    cases ho : oddEdge G i with
    | false =>
      have hf : Sum.inl i ∉ F := by
        intro hf
        have hh := (ha (.inl i) hf).1
        simp [reduced, model, ho] at hh
      cases hc : edgeCrosses (project U) (edgeAt G i) <;>
        simp [reconstruction, ho, hf, cheap, hc, ← cheaper_cost]
    | true =>
      cases hc : edgeCrosses (project U) (edgeAt G i) <;>
        simp [reconstruction, ho, hc]
  · apply Finset.sum_congr rfl
    intro v _
    have hf : Sum.inr v ∉ F := by
      intro hf
      have hh := (ha (.inr v) hf).1
      simp [reduced, model] at hh
    cases hu : U (some v) <;> simp [model, reduced, crossing, hr, reconstruction, project, hf, hu]

theorem encoding_cost_le {n : Nat} (G : CompactInstance n) (mu nu : Int)
    (p : Pair G) :
    originalCost (model G mu nu) (lift p.1) (encoding G p) ≤ pairCost G mu nu p := by
  rw [originalCost, Fintype.sum_sum_type, pairCost]
  conv_rhs => rw [Nat.add_comm]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro i _
    change (if edgeCrosses p.1 (edgeAt G i) then
      (if Sum.inl i ∈ encoding G p then (if oddEdge G i then cost1 G mu nu i else 0)
       else if oddEdge G i then cost0 G nu i else min (cost0 G nu i) (cost1 G mu nu i)) else 0) ≤ _
    cases hc : edgeCrosses p.1 (edgeAt G i) <;> cases ho : oddEdge G i <;> cases hf : p.2 i <;>
      simp [encoding, ho, hf]
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro v _
    cases hu : p.1 v <;> simp [model, reduced, crossing, lift, encoding, hu]

theorem pair_cost_residual {n : Nat} (G : CompactInstance n) (ha : Active G)
    (mu nu : Int) (hnu : 0 < nu) (hD : degreeBound G ≤ mu /. nu)
    (p : Pair G) (hb : BoundarySelected G p) :
    (pairCost G mu nu p : Int) = mu*B G p - nu*A G p + mu := by
  have hn := cleared_costs_nonnegative G ha mu nu hnu hD
  have hv : ((selectedVertices p.1).map (clearedDegreeCost G mu nu)).sum =
      ∑ v, if p.1 v then clearedDegreeCost G mu nu v else 0 := by
    rw [selectedVertices, list_filter_sum]
    simp [List.finRange, List.map_ofFn, List.sum_ofFn]
  have hu : (((List.finRange G.support.length).filter
      fun i => edgeCrosses p.1 (edgeAt G i) && !(p.2 i)).map
      (clearedUnselectedCost G mu nu)).sum =
      ∑ i, if edgeCrosses p.1 (edgeAt G i) && !(p.2 i) then
        clearedUnselectedCost G mu nu i else 0 := by
    rw [list_filter_sum]
    simp [List.finRange, List.map_ofFn, List.sum_ofFn]
  have hs : (((List.finRange G.support.length).filter p.2).map
      (clearedSelectedCost G mu nu)).sum =
      ∑ i, if p.2 i then clearedSelectedCost G mu nu i else 0 := by
    rw [list_filter_sum]
    simp [List.finRange, List.map_ofFn, List.sum_ofFn]
  have hid : (pairCost G mu nu p : Int) = clearedSlackSum G p mu nu + mu := by
    unfold clearedSlackSum
    rw [hv, hu, hs]
    simp only [sub_add_cancel, pairCost, Nat.cast_add, Nat.cast_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro v _
      cases p.1 v <;> simp [Int.toNat_of_nonneg (hn.1 v)]
    · apply Finset.sum_congr rfl
      intro i _
      have h0 := Int.toNat_of_nonneg (hn.2.1 i)
      have h1 := Int.toNat_of_nonneg (hn.2.2 i)
      cases hf : p.2 i <;> cases hc : edgeCrosses p.1 (edgeAt G i) <;>
        simp [cost0, cost1, clearedUnselectedCost, clearedSelectedCost] at h0 h1 ⊢
      · exact h0
      · exact False.elim (by have := hb i hf; simp [hc] at this)
      · exact h1
  rw [hid, cleared_slack_sum_identity G p hb]

/-- Fixed numbering of the augmented vertex set; the extra vertex is last. -/
def vertexEquiv (n : Nat) : Vertex n ≃ Fin (n+1) := (finSuccEquiv' (Fin.last n)).symm

def solve {n : Nat} (G : CompactInstance n) (mu nu : Int) : Option (Pair G) :=
  (relabeledSolve (vertexEquiv n) none (model G mu nu)).map
    (fun p => reconstruction G mu nu p.1 p.2)

/-- The implemented oracle returns an actual whole-class odd pair minimizing
the exact unreduced residual. It has no assumed blossom or cut-tree oracle. -/
theorem solve_correct {n : Nat} (G : CompactInstance n) (ha : Active G)
    (mu nu : Int) (hnu : 0 < nu) (hD : degreeBound G ≤ mu /. nu)
    (p : Pair G) (hp : solve G mu nu = some p) :
    OddPair G p ∧ ∀ q, OddPair G q →
      mu*B G p - nu*A G p ≤ mu*B G q - nu*A G q := by
  obtain ⟨a,ha',rfl⟩ := Option.map_eq_some_iff.mp hp
  have hc := relabeled_solver_correct (vertexEquiv n) none (model G mu nu)
    (terminal_even G mu nu) a ha'
  have hodd := reconstruction_odd G mu nu a.1 a.2 hc.1 hc.2.1
  refine ⟨hodd, ?_⟩
  intro q hq
  have hm := hc.2.2 (lift q.1) (encoding G q) (encoding_blossom G mu nu q hq)
  rw [reconstruction_cost G mu nu a.1 a.2 hc.1 hc.2.1.1] at hm
  have hh := hm.trans (encoding_cost_le G mu nu q)
  have hhi : (pairCost G mu nu (reconstruction G mu nu a.1 a.2) : Int) ≤
      (pairCost G mu nu q : Int) := by exact_mod_cast hh
  rw [pair_cost_residual G ha mu nu hnu hD _ hodd.2.1,
    pair_cost_residual G ha mu nu hnu hD q hq.2.1] at hhi
  omega

/-- The explicit absence flag is equivalent to absence of every whole-class
odd pair, including the zero-denominator family. -/
theorem solve_none_iff {n : Nat} (G : CompactInstance n) (mu nu : Int) :
    solve G mu nu = none ↔ ¬∃ p, OddPair G p := by
  rw [solve, Option.map_eq_none_iff,
    relabeled_solver_none_iff (vertexEquiv n) none (model G mu nu) (terminal_even G mu nu)]
  constructor
  · rintro hn ⟨p,hp⟩
    exact hn ⟨lift p.1, encoding G p, encoding_blossom G mu nu p hp⟩
  · rintro hn ⟨U,F,hF⟩
    apply hn
    refine ⟨reconstruction G mu nu (rootOut U) F, ?_⟩
    exact reconstruction_odd G mu nu (rootOut U) F (root_out_root U)
      ((root_out_blossom G mu nu U F).mpr hF)

theorem augmented_vertex_count (n : Nat) : Fintype.card (Vertex n) = n+1 := by
  simp [Vertex]

theorem augmented_edge_count {n : Nat} (G : CompactInstance n) :
    Fintype.card (Edge G) = G.support.length+n := by
  simp [Edge]

/-- The same actual tree used by `solve` makes n ordinary max-flow calls. -/
theorem solve_flow_count {n : Nat} (G : CompactInstance n) (mu nu : Int) :
    (GomoryHu.fullTree executableCutEngine ((vertexEquiv n) none)
      (baseEdges (reduced (transportOriginal (vertexEquiv n) (model G mu nu))))).calls = n := by
  simpa using GomoryHu.full_tree_call_count executableCutEngine
    ((vertexEquiv n) none) (baseEdges (reduced (transportOriginal (vertexEquiv n) (model G mu nu))))

theorem solve_scan_count {n : Nat} (G : CompactInstance n) (mu nu : Int) :
    (scanCandidates (reduced (transportOriginal (vertexEquiv n) (model G mu nu)))
      (actualBasis ((vertexEquiv n) none)
        (reduced (transportOriginal (vertexEquiv n) (model G mu nu))))).length ≤ n := by
  have h := (lrt_ordinary_flow_count ((vertexEquiv n) none)
    (reduced (transportOriginal (vertexEquiv n) (model G mu nu)))).2
  simpa using h

end Paper2Math.LRTWholeClass
