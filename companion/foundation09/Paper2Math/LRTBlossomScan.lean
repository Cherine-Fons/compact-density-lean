import Paper2Math.LRTCutBasis
import Paper2.ParityCutSolver

/-!
Exact LRT scan with cleared nonnegative integer costs. A corrected blossom is
a shore together with allowed parity flips on crossing edges. The local scan
uses no flips or one cheapest flip; the global scan examines the fundamental
cut-tree shores. Forbidden flips are represented by `allowed = false`, never
by a large finite substitute for infinity.
-/
noncomputable section
open scoped BigOperators
namespace Paper2Math.LRT
open Paper2

structure ReducedInstance (V E : Type) where
  order : InputOrder E
  left : E → V
  right : E → V
  weight : E → Nat
  fee : E → Nat
  allowed : E → Bool
  terminal : V → ZMod 2

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

def crossing (D : ReducedInstance V E) (U : V → Bool) (e : E) : Bool :=
  xor (U (D.left e)) (U (D.right e))

def baseCost (D : ReducedInstance V E) (U : V → Bool) : Nat :=
  ∑ e, if crossing D U e then D.weight e else 0

def blossomCost (D : ReducedInstance V E) (U : V → Bool) (F : Finset E) : Nat :=
  baseCost D U + ∑ e ∈ F, D.fee e

def AllowedFlips (D : ReducedInstance V E) (U : V → Bool) (F : Finset E) : Prop :=
  ∀ e ∈ F, D.allowed e = true ∧ crossing D U e = true

def Blossom (D : ReducedInstance V E) (U : V → Bool) (F : Finset E) : Prop :=
  AllowedFlips D U F ∧ linearParity D.terminal U + (F.card : ZMod 2) ≠ 0

def eligible (D : ReducedInstance V E) (U : V → Bool) : List E :=
  D.order.items.filter (fun e => D.allowed e && crossing D U e)

omit [Fintype V] [Fintype E] [Fintype I] in
theorem mem_eligible (D : ReducedInstance V E) (U : V → Bool) (e : E) :
    e ∈ eligible D U ↔ D.allowed e = true ∧ crossing D U e = true := by
  simp [eligible]

def localSolve (D : ReducedInstance V E) (U : V → Bool) : Option (Finset E) :=
  if linearParity D.terminal U ≠ 0 then some ∅
  else (GR.integerArgmin (fun e => (D.fee e : Int)) (eligible D U)).map (fun e => {e})

omit [Fintype E] [Fintype I] in
theorem local_solve_admissible (D : ReducedInstance V E) (U : V → Bool)
    (F : Finset E) (hF : localSolve D U = some F) : Blossom D U F := by
  classical
  unfold localSolve at hF
  split at hF
  · rename_i hp
    cases hF
    exact ⟨by simp [AllowedFlips], by simpa using hp⟩
  · rename_i hp
    obtain ⟨e, he, hsingle⟩ := Option.map_eq_some_iff.mp hF
    subst F
    have hel := (mem_eligible D U e).mp (GR.integer_argmin_mem _ _ e he)
    refine ⟨?_, ?_⟩
    · intro d hd
      have hd' : d = e := Finset.mem_singleton.mp hd
      exact hd' ▸ hel
    · simp only [not_not] at hp
      simp [hp]

omit [Fintype E] [Fintype I] in
theorem even_blossom_has_flip (D : ReducedInstance V E) (U : V → Bool)
    (F : Finset E) (hF : Blossom D U F) (hp : linearParity D.terminal U = 0) :
    F.Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  have hh := hF.2
  simp [he, hp] at hh

omit [Fintype I] in
theorem local_solve_exists_of_eligible (D : ReducedInstance V E) (U : V → Bool)
    (e : E) (he : D.allowed e = true ∧ crossing D U e = true) :
    ∃ F, localSolve D U = some F ∧ blossomCost D U F ≤ baseCost D U + D.fee e := by
  classical
  unfold localSolve
  split
  · exact ⟨∅, rfl, by simp [blossomCost]⟩
  · cases harg : GR.integerArgmin (fun e => (D.fee e : Int)) (eligible D U) with
    | none =>
      have hnil := (GR.integer_argmin_none_iff _ _).mp harg
      have hm := (mem_eligible D U e).mpr he
      rw [hnil] at hm
      cases hm
    | some a =>
      refine ⟨{a}, rfl, ?_⟩
      have hle := GR.integer_argmin_le _ _ a harg e ((mem_eligible D U e).mpr he)
      have hn : D.fee a ≤ D.fee e := by exact_mod_cast hle
      simpa [blossomCost] using Nat.add_le_add_left hn (baseCost D U)

omit [Fintype I] in
theorem local_solve_none_iff (D : ReducedInstance V E) (U : V → Bool) :
    localSolve D U = none ↔ ¬∃ F, Blossom D U F := by
  classical
  constructor
  · intro hn ⟨F, hF⟩
    by_cases hp : linearParity D.terminal U = 0
    · obtain ⟨e, he⟩ := even_blossom_has_flip D U F hF hp
      obtain ⟨S, hs, _⟩ := local_solve_exists_of_eligible D U e (hF.1 e he)
      rw [hn] at hs
      cases hs
    · simp [localSolve, hp] at hn
  · intro hn
    cases h : localSolve D U with
    | none => rfl
    | some F => exact False.elim (hn ⟨F, local_solve_admissible D U F h⟩)

omit [Fintype I] in
theorem local_solve_minimum (D : ReducedInstance V E) (U : V → Bool)
    (S F : Finset E) (hS : localSolve D U = some S) (hF : Blossom D U F) :
    blossomCost D U S ≤ blossomCost D U F := by
  classical
  by_cases hp : linearParity D.terminal U = 0
  · obtain ⟨e, he⟩ := even_blossom_has_flip D U F hF hp
    obtain ⟨A, hA, hle⟩ := local_solve_exists_of_eligible D U e (hF.1 e he)
    have heq : A = S := Option.some.inj (hA.symm.trans hS)
    subst A
    have hfee : D.fee e ≤ ∑ a ∈ F, D.fee a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) he
    exact hle.trans (Nat.add_le_add_left hfee _)
  · have he : S = ∅ := Option.some.inj (hS.symm.trans (by simp [localSolve, hp]))
    subst S
    simp [blossomCost]

def BasisMinimum (D : ReducedInstance V E) (B : CutBasis V I) : Prop :=
  ∀ i U, xor (U (B.left i)) (U (B.right i)) = true →
    baseCost D (B.shore i) ≤ baseCost D U

/-- LRT Theorem 4.2: every blossom is dominated by a locally optimal blossom
on one of the fundamental tree shores. -/
theorem cut_tree_blossom_coverage (D : ReducedInstance V E) (B : CutBasis V I)
    (heven : (∑ v, D.terminal v) = 0) (hmin : BasisMinimum D B)
    (U : V → Bool) (F : Finset E) (hF : Blossom D U F) :
    ∃ i S, localSolve D (B.shore i) = some S ∧
      blossomCost D (B.shore i) S ≤ blossomCost D U F := by
  classical
  by_cases hp : linearParity D.terminal U = 0
  · obtain ⟨e, he⟩ := even_blossom_has_flip D U F hF hp
    have hel := hF.1 e he
    obtain ⟨i, hi, hsep⟩ := cut_basis_separating_edge B U (D.left e) (D.right e) hel.2
    obtain ⟨S, hS, hcost⟩ := local_solve_exists_of_eligible D (B.shore i) e ⟨hel.1, hsep⟩
    refine ⟨i, S, hS, hcost.trans ?_⟩
    apply Nat.add_le_add (hmin i U hi)
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) he
  · obtain ⟨i, hi, hodd⟩ := cut_basis_linear_odd_edge B D.terminal U heven hp
    refine ⟨i, ∅, by simp [localSolve, hodd], ?_⟩
    simpa [blossomCost] using (hmin i U hi).trans (Nat.le_add_right _ _)

def scanCandidates (D : ReducedInstance V E) (B : CutBasis V I) : List ((V → Bool) × Finset E) :=
  B.order.items.filterMap (fun i => (localSolve D (B.shore i)).map (fun F => (B.shore i,F)))

def solveBlossom (D : ReducedInstance V E) (B : CutBasis V I) : Option ((V → Bool) × Finset E) :=
  GR.integerArgmin (fun p => (blossomCost D p.1 p.2 : Int)) (scanCandidates D B)

omit [Fintype E] in
theorem scan_candidate_iff (D : ReducedInstance V E) (B : CutBasis V I)
    (p : (V → Bool) × Finset E) :
    p ∈ scanCandidates D B ↔ ∃ i, localSolve D (B.shore i) = some p.2 ∧ B.shore i = p.1 := by
  classical
  simp only [scanCandidates, List.mem_filterMap, InputOrder.mem_items, true_and,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨i,F,hF,hp⟩
    cases hp
    exact ⟨i,hF,rfl⟩
  · rintro ⟨i,hF,hi⟩
    exact ⟨i,p.2,hF,Prod.ext hi rfl⟩

theorem blossom_solver_correct (D : ReducedInstance V E) (B : CutBasis V I)
    (heven : (∑ v, D.terminal v) = 0) (hmin : BasisMinimum D B)
    (p : (V → Bool) × Finset E) (hp : solveBlossom D B = some p) :
    Blossom D p.1 p.2 ∧ ∀ U F, Blossom D U F → blossomCost D p.1 p.2 ≤ blossomCost D U F := by
  have hm := GR.integer_argmin_mem _ _ p hp
  obtain ⟨i,hi,he⟩ := (scan_candidate_iff D B p).mp hm
  refine ⟨he ▸ local_solve_admissible D (B.shore i) p.2 hi, ?_⟩
  intro U F hF
  obtain ⟨j,S,hS,hle⟩ := cut_tree_blossom_coverage D B heven hmin U F hF
  have hmem := (scan_candidate_iff D B (B.shore j,S)).mpr ⟨j,hS,rfl⟩
  have hv := GR.integer_argmin_le _ _ p hp _ hmem
  have hvn : blossomCost D p.1 p.2 ≤ blossomCost D (B.shore j) S := by exact_mod_cast hv
  exact hvn.trans hle

theorem blossom_solver_none_iff (D : ReducedInstance V E) (B : CutBasis V I)
    (heven : (∑ v, D.terminal v) = 0) (hmin : BasisMinimum D B) :
    solveBlossom D B = none ↔ ¬∃ U F, Blossom D U F := by
  classical
  constructor
  · intro hn ⟨U,F,hF⟩
    obtain ⟨i,S,hS,_⟩ := cut_tree_blossom_coverage D B heven hmin U F hF
    have hm := (scan_candidate_iff D B (B.shore i,S)).mpr ⟨i,hS,rfl⟩
    have he := (GR.integer_argmin_none_iff _ _).mp hn
    rw [he] at hm
    cases hm
  · intro hn
    cases h : solveBlossom D B with
    | none => rfl
    | some p => exact False.elim (hn ⟨p.1,p.2,(blossom_solver_correct D B heven hmin p h).1⟩)

omit [Fintype E] in
theorem scan_candidates_length (D : ReducedInstance V E) (B : CutBasis V I) :
    (scanCandidates D B).length ≤ Fintype.card I := by
  have h := List.length_filterMap_le (l := B.order.items)
    (f := fun i => (localSolve D (B.shore i)).map (fun F => (B.shore i,F)))
  simpa [scanCandidates] using h

omit [Fintype V] in
theorem eligible_length (D : ReducedInstance V E) (U : V → Bool) :
    (eligible D U).length ≤ Fintype.card E := by
  have h := List.length_filter_le (fun e => D.allowed e && crossing D U e) D.order.items
  simpa [eligible] using h

end Paper2Math.LRT
