import Paper2.GRParityReduction
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The separating-pair theorem for arbitrary real-valued submodular objectives.
The Boolean lattice and modular-parity lemmas are reused from the frozen core.
The weak witness uses a finite maximum below the optimum; no integer gap,
capacity encoding, strict positivity, or uniqueness of optimum is assumed.
-/
noncomputable section
namespace Paper2Math.GRReal
open Paper2 Paper2.GR

def Submodular {n : Nat} (C : Shore n → Prop) (f : Shore n → ℝ) : Prop :=
  ∀ U W, C U → C W → f (meet U W) + f (join U W) ≤ f U + f W

private theorem finite_list_minimum {α : Type} (f : α → ℝ) (xs : List α)
    (hne : xs ≠ []) : ∃ x ∈ xs, ∀ y ∈ xs, f x ≤ f y := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, by simp, by simp⟩
    | cons z zs =>
      obtain ⟨b, hb, hbest⟩ := ih (by simp)
      by_cases hx : f x ≤ f b
      · refine ⟨x, by simp, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_refl _
        · exact le_trans hx (hbest y hy)
      · refine ⟨b, by simp [hb], ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · linarith
        · exact hbest y hy

/-- Every nonempty finite shore family has an objective minimizer. -/
theorem finite_minimum {n : Nat} (D : Shore n → Prop) (f : Shore n → ℝ)
    (hne : ∃ U, D U) : ∃ U, D U ∧ ∀ W, D W → f U ≤ f W := by
  classical
  let xs := (allShores n).filter (fun U => decide (D U))
  have hm (U : Shore n) : U ∈ xs ↔ D U := by simp [xs, mem_allShores]
  have hxs : xs ≠ [] := by
    obtain ⟨U, hU⟩ := hne
    intro he
    have hu := (hm U).mpr hU
    simp [he] at hu
  obtain ⟨U, hU, hbest⟩ := finite_list_minimum f xs hxs
  exact ⟨U, (hm U).mp hU, fun W hW => hbest W ((hm W).mpr hW)⟩

/-- Proper subshores in the lattice below a fixed objective threshold. -/
def LowSet {n : Nat} (C : Shore n → Prop) (f : Shore n → ℝ)
    (S : Shore n) (K : ℝ) (X : Shore n) : Prop :=
  C X ∧ subset X S ∧ X ≠ S ∧ f X ≤ K

def MaxLowSet {n : Nat} (C : Shore n → Prop) (f : Shore n → ℝ)
    (S : Shore n) (K : ℝ) (X : Shore n) : Prop :=
  LowSet C f S K X ∧ ∀ Y, LowSet C f S K Y → subset X Y → Y = X

private theorem join_subset {n : Nat} {U W S : Shore n}
    (hu : subset U S) (hw : subset W S) : subset (join U W) S := by
  intro v hv
  have hh : U v = true ∨ W v = true := Bool.or_eq_true_iff.mp hv
  exact hh.elim (hu v) (hw v)

/-- ℝersecting a low set with a maximal low set stays below the threshold. -/
theorem low_intersection_maximal {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    (hC : Lattice C) (hf : Submodular C f) (S : Shore n) (K : ℝ)
    (hKS : K ≤ f S) (D T : Shore n) (hD : LowSet C f S K D)
    (hT : MaxLowSet C f S K T) : LowSet C f S K (meet D T) := by
  have hlat := hC D T hD.1 hT.1.1
  have hsub := subset_trans (meet_subset_right D T) hT.1.2.1
  have hproper : meet D T ≠ S := by
    intro he
    have hST : subset S T := he ▸ meet_subset_right D T
    exact hT.1.2.2.1 (Paper2.GR.subset_antisymm hT.1.2.1 hST)
  refine ⟨hlat.1, hsub, hproper, ?_⟩
  by_cases hDT : subset D T
  · rw [meet_eq_left hDT]
    exact hD.2.2.2
  · have hjoinLower : K ≤ f (join D T) := by
      by_cases he : join D T = S
      · simpa [he] using hKS
      · apply Classical.byContradiction
        intro hh
        have hlow : LowSet C f S K (join D T) :=
          ⟨hlat.2, join_subset hD.2.1 hT.1.2.1, he, by linarith⟩
        have heq := hT.2 (join D T) hlow (subset_join_right D T)
        have hDT' : subset D T := heq ▸ subset_join_left D T
        exact hDT hDT'
    have hsm := hf D T hD.1 hT.1.1
    have hd := hD.2.2.2
    have ht := hT.1.2.2.2
    linarith

/-- Every nonempty intersection of maximal low proper subshores is low. -/
theorem maximal_low_intersections {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    (hC : Lattice C) (hf : Submodular C f) (S : Shore n) (K : ℝ)
    (hKS : K ≤ f S) (xs : List (Shore n)) (hne : xs ≠ [])
    (hx : ∀ X ∈ xs, MaxLowSet C f S K X) : LowSet C f S K (intersection xs) := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons X xs ih =>
    have hX := hx X (by simp)
    cases xs with
    | nil => simpa [intersection_singleton] using hX.1
    | cons Y ys =>
      have ht := ih (by simp) (fun Z hZ => hx Z (by simp [hZ]))
      have hi := low_intersection_maximal hC hf S K hKS (intersection (Y :: ys)) X ht hX
      simpa [intersection, meet_comm X] using hi

/-- The finite-cover contradiction underlying both GR separating-witness lemmas. -/
theorem threshold_inside_witness {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    {P : Shore n → Bool} (hC : Lattice C) (hf : Submodular C f)
    (hp : ModularParity P) (S : Shore n) (K : ℝ) (hKS : K ≤ f S)
    (hne : ∃ a, S a = true)
    (hwrong : ∀ X, LowSet C f S K X → P X ≠ P S) :
    ∃ a, S a = true ∧ ∀ X, C X → subset X S → X ≠ S → X a = true → K < f X := by
  classical
  apply Classical.byContradiction
  intro hn
  have cover : ∀ a, S a = true → ∃ X, MaxLowSet C f S K X ∧ X a = true := by
    intro a ha
    by_cases hbad : ∃ Y, LowSet C f S K Y ∧ Y a = true
    · obtain ⟨Y, hY, hYa⟩ := hbad
      obtain ⟨X, hX, hYX, hm⟩ := maximal_extension (LowSet C f S K) Y hY
      exact ⟨X, ⟨hX, hm⟩, hYX a hYa⟩
    · apply False.elim
      apply hn
      refine ⟨a, ha, ?_⟩
      intro X hX hXS hproper hXa
      apply Classical.byContradiction
      intro hc
      exact hbad ⟨X, ⟨hX, hXS, hproper, by linarith⟩, hXa⟩
  let maxima := (allShores n).filter (fun X => decide (MaxLowSet C f S K X))
  have hmem (X : Shore n) : X ∈ maxima ↔ MaxLowSet C f S K X := by
    simp [maxima, mem_allShores]
  have hmaxima : maxima ≠ [] := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨X, hX, _⟩ := cover a ha
    intro hempty
    have hh := (hmem X).mpr hX
    simp [hempty] at hh
  have hunion : union maxima = S := by
    apply Paper2.GR.subset_antisymm
    · intro v hv
      obtain ⟨X, hm, hXv⟩ := (union_membership maxima v).mp hv
      exact (hmem X).mp hm |>.1.2.1 v hXv
    · intro v hv
      obtain ⟨X, hm, hXv⟩ := cover v hv
      exact (union_membership maxima v).mpr ⟨X, (hmem X).mpr hm, hXv⟩
  have hparity : P (union maxima) = !(P S) := by
    apply parity_of_union_from_intersections hp maxima hmaxima (!(P S))
    intro ys hy hys
    have hi := maximal_low_intersections hC hf S K hKS ys hy
      (fun X hX => (hmem X).mp (hys X hX))
    have hw := hwrong (intersection ys) hi
    cases hs : P S <;> cases hiP : P (intersection ys) <;> simp [hs, hiP] at hw ⊢
  rw [hunion] at hparity
  cases hs : P S <;> simp [hs] at hparity

/-- GR Lemma 14, for real objectives and modular parity. -/
theorem strict_inside_witness {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    {P : Shore n → Bool} (hC : Lattice C) (hf : Submodular C f)
    (hp : ModularParity P) (S : Shore n) (hne : ∃ a, S a = true)
    (hminimal : ∀ X, C X → P X = P S → subset X S → f X ≤ f S → X = S) :
    ∃ a, S a = true ∧ ∀ X, C X → subset X S → X ≠ S → X a = true → f S < f X := by
  apply threshold_inside_witness hC hf hp S (f S) (le_refl _) hne
  intro X hX heq
  exact hX.2.2.1 (hminimal X hX.1 heq hX.2.1 hX.2.2.2)

/-- The weak inside witness uses only finite real order, without a unit gap. -/
theorem weak_inside_witness {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    {P : Shore n → Bool} (hC : Lattice C) (hf : Submodular C f)
    (hp : ModularParity P) (S : Shore n) (hne : ∃ a, S a = true)
    (hmin : ∀ X, C X → P X = P S → f S ≤ f X) :
    ∃ a, S a = true ∧ ∀ X, C X → subset X S → X a = true → f S ≤ f X := by
  classical
  by_cases hlow : ∃ X, C X ∧ f X < f S
  · obtain ⟨Z, hZ, hmax⟩ := finite_minimum (fun X => C X ∧ f X < f S)
      (fun X => -f X) hlow
    have hw : ∀ X, LowSet C f S (f Z) X → P X ≠ P S := by
      intro X hX hpX
      have hm := hmin X hX.1 hpX
      have hb := hX.2.2.2
      have hz := hZ.2
      linarith
    obtain ⟨a, ha, hbound⟩ := threshold_inside_witness hC hf hp S (f Z)
      (le_of_lt hZ.2) hne hw
    refine ⟨a, ha, ?_⟩
    intro X hX hXS hXa
    by_cases heq : X = S
    · subst X
      exact le_refl _
    · have hb := hbound X hX hXS heq hXa
      by_contra hn
      have hlt : f X < f S := lt_of_not_ge hn
      have hm := hmax X ⟨hX, hlt⟩
      linarith
  · obtain ⟨a, ha⟩ := hne
    refine ⟨a, ha, ?_⟩
    intro X hX _ _
    by_contra hn
    exact hlow ⟨X, hX, lt_of_not_ge hn⟩

theorem submodular_complement {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    (hf : Submodular C f) :
    Submodular (fun U => C (complement U)) (fun U => f (complement U)) := by
  intro U W hU hW
  have h := hf (complement U) (complement W) hU hW
  change f (complement (meet U W)) + f (complement (join U W)) ≤
    f (complement U) + f (complement W)
  rw [complement_meet, complement_join]
  linarith

/-- GR Lemma 13, obtained by applying the weak inside witness to complements. -/
theorem weak_outside_witness {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    {P : Shore n → Bool} (hC : Lattice C) (hf : Submodular C f)
    (hp : ModularParity P) (S : Shore n) (hne : ∃ b, S b = false)
    (hmin : ∀ X, C X → P X = P S → f S ≤ f X) :
    ∃ b, S b = false ∧ ∀ X, C X → subset S X → X b = false → f S ≤ f X := by
  have hne' : ∃ b, complement S b = true := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, by simp [complement, hb]⟩
  have hmin' : ∀ X, C (complement X) →
      P (complement X) = P (complement (complement S)) →
      f (complement (complement S)) ≤ f (complement X) := by
    intro X hX hpX
    simpa only [complement_complement] using
      hmin (complement X) hX (by simpa only [complement_complement] using hpX)
  obtain ⟨b, hb, hbound⟩ := weak_inside_witness (lattice_complement hC)
    (submodular_complement hf) (modular_parity_complement hp) (complement S) hne' hmin'
  refine ⟨b, by simpa [complement] using hb, ?_⟩
  intro X hX hSX hXb
  have hx := hbound (complement X) (by simpa only [complement_complement] using hX)
    (complement_subset hSX) (by simp [complement, hXb])
  simpa only [complement_complement] using hx

def LeastMinimizer {n : Nat} (C : Shore n → Prop) (f : Shore n → ℝ)
    (S : Shore n) : Prop :=
  C S ∧ (∀ W, C W → f S ≤ f W) ∧
    (∀ W, C W → f W = f S → subset S W)

/--
The separating pair exists for every inclusion-minimal optimum of a modular
parity class in a finite lattice. This proves the coverage step of GR Theorem 2;
no oracle coverage hypothesis is assumed.
-/
theorem least_minimizer_for_some_pair {n : Nat} {C : Shore n → Prop}
    {f : Shore n → ℝ} {P : Shore n → Bool} (hC : Lattice C)
    (hf : Submodular C f) (hp : ModularParity P) (S : Shore n) (hS : C S)
    (hne : ∃ a, S a = true) (hproper : ∃ b, S b = false)
    (hmin : ∀ X, C X → P X = P S → f S ≤ f X)
    (hminimal : ∀ X, C X → P X = P S → subset X S → f X ≤ f S → X = S) :
    ∃ a b, S a = true ∧ S b = false ∧ LeastMinimizer (ForcedPair C a b) f S := by
  obtain ⟨a, ha, hins⟩ := strict_inside_witness hC hf hp S hne hminimal
  obtain ⟨b, hb, hout⟩ := weak_outside_witness hC hf hp S hproper hmin
  refine ⟨a, b, ha, hb, ⟨hS, ha, hb⟩, ?_, ?_⟩
  · intro W hW
    have hl := hC S W hS hW.1
    have hm : f S ≤ f (meet S W) := by
      by_cases he : meet S W = S
      · simp [he]
      · have hh := hins (meet S W) hl.1 (meet_subset_left S W) he
          (by simp [meet, ha, hW.2.1])
        linarith
    have hj := hout (join S W) hl.2 (subset_join_left S W)
      (by simp [join, hb, hW.2.2])
    have hs := hf S W hS hW.1
    linarith
  · intro W hW heq
    have hl := hC S W hS hW.1
    have hj := hout (join S W) hl.2 (subset_join_left S W)
      (by simp [join, hb, hW.2.2])
    have hs := hf S W hS hW.1
    have he : meet S W = S := by
      apply Classical.byContradiction
      intro hne
      have hm := hins (meet S W) hl.1 (meet_subset_left S W) hne
        (by simp [meet, ha, hW.2.1])
      linarith
    exact he ▸ meet_subset_right S W

/-- A minimum can be chosen inclusion-minimal, with no tie-breaking hypothesis. -/
theorem minimal_optimum_exists {n : Nat} (C : Shore n → Prop)
    (f : Shore n → ℝ) (P : Shore n → Bool) (q : Bool)
    (hne : ∃ U, C U ∧ P U = q) :
    ∃ S, C S ∧ P S = q ∧
      (∀ X, C X → P X = q → f S ≤ f X) ∧
      (∀ X, C X → P X = q → subset X S → f X ≤ f S → X = S) := by
  obtain ⟨U, hU, hbest⟩ := finite_minimum (fun X => C X ∧ P X = q) f hne
  obtain ⟨S, hS, hcard⟩ := finite_minimum
    (fun X => C X ∧ P X = q ∧ f X = f U)
    (fun X => ((selectedVertices X).length : ℝ)) ⟨U, hU.1, hU.2, rfl⟩
  refine ⟨S, hS.1, hS.2.1, ?_, ?_⟩
  · intro X hX hpX
    rw [hS.2.2]
    exact hbest X ⟨hX, hpX⟩
  · intro X hX hpX hXS hcost
    have hl := hbest X ⟨hX, hpX⟩
    have he : f X = f U := by linarith
    have hc := hcard X ⟨hX, hpX, he⟩
    exact eq_of_subset_card_le hXS (by exact_mod_cast hc)

/-- Least ordinary minimizers are unique as shores, including equal-value ties. -/
theorem least_minimizer_unique {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    {U W : Shore n} (hU : LeastMinimizer C f U) (hW : LeastMinimizer C f W) : U = W := by
  have hu := hU.2.1 W hW.1
  have hw := hW.2.1 U hU.1
  have he : f W = f U := by linarith
  exact Paper2.GR.subset_antisymm (hU.2.2 W hW.1 he) (hW.2.2 U hU.1 he.symm)

/-- Complete finite-lattice GR closure, including existence of a minimal optimum. -/
theorem parity_optimum_is_pair_minimum {n : Nat} {C : Shore n → Prop}
    {f : Shore n → ℝ} {P : Shore n → Bool} (hC : Lattice C)
    (hf : Submodular C f) (hp : ModularParity P) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false))
    (hne : ∃ U, C U ∧ P U = q) :
    ∃ S a b, C S ∧ P S = q ∧ LeastMinimizer (ForcedPair C a b) f S ∧
      (∀ X, C X → P X = q → f S ≤ f X) := by
  obtain ⟨S, hS, hpS, hmin, hminimal⟩ := minimal_optimum_exists C f P q hne
  obtain ⟨ha, hb⟩ := hseparated S hS
  obtain ⟨a, b, _, _, hleast⟩ := least_minimizer_for_some_pair hC hf hp S hS ha hb
    (fun X hX hpX => hmin X hX (hpX.trans hpS))
    (fun X hX hpX hXS hval => hminimal X hX (hpX.trans hpS) hXS hval)
  exact ⟨S, a, b, hS, hpS, hleast, hmin⟩

/-- Intersections of ordinary minimizers are minimizers; the finite lattice
therefore has a unique least minimizer, even when objective ties occur. -/
theorem least_minimizer_exists {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    (hC : Lattice C) (hf : Submodular C f) (hne : ∃ U, C U) :
    ∃ U, LeastMinimizer C f U := by
  obtain ⟨S, hS, _, hmin, hminimal⟩ := minimal_optimum_exists C f (fun _ => false) false
    (by obtain ⟨U, hU⟩ := hne; exact ⟨U, hU, rfl⟩)
  refine ⟨S, hS, (fun W hW => hmin W hW rfl), ?_⟩
  intro W hW heq
  have hl := hC S W hS hW
  have hs := hf S W hS hW
  have hj := hmin (join S W) hl.2 rfl
  have hm : f (meet S W) ≤ f S := by linarith
  have he := hminimal (meet S W) hl.1 rfl (meet_subset_left S W) hm
  exact he ▸ meet_subset_right S W

theorem forced_pair_lattice {n : Nat} {C : Shore n → Prop} (hC : Lattice C)
    (a b : Fin n) : Lattice (ForcedPair C a b) := by
  intro U W hU hW
  have hl := hC U W hU.1 hW.1
  exact ⟨⟨hl.1, by simp [meet, hU.2.1, hW.2.1],
    by simp [meet, hU.2.2, hW.2.2]⟩,
    ⟨hl.2, by simp [join, hU.2.1, hW.2.1],
    by simp [join, hU.2.2, hW.2.2]⟩⟩

theorem forced_pair_least_minimizer_exists {n : Nat} {C : Shore n → Prop}
    {f : Shore n → ℝ} (hC : Lattice C) (hf : Submodular C f)
    (a b : Fin n) (hne : ∃ U, ForcedPair C a b U) :
    ∃ U, LeastMinimizer (ForcedPair C a b) f U := by
  exact least_minimizer_exists (forced_pair_lattice hC a b)
    (fun U W hU hW => hf U W hU.1 hW.1) hne

end Paper2Math.GRReal
