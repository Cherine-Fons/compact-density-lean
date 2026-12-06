import Paper2.AtomicFamilies
import Paper2.FiniteSelections
import Paper2.SignRouting

/-!
A finite Boolean-shore proof of the Goemans--Ramakrishnan witness theorem.
The substantive separating-witness existence proof is developed here, rather
than imported as an axiom. The finite enumeration below is used in existence
arguments, not charged as an implementation of the parity-cut algorithm.
-/

namespace Paper2
namespace GR

def subset {n : Nat} (U W : Shore n) : Prop := ∀ v, U v = true → W v = true
def meet {n : Nat} (U W : Shore n) : Shore n := fun v => U v && W v
def join {n : Nat} (U W : Shore n) : Shore n := fun v => U v || W v
def complement {n : Nat} (U : Shore n) : Shore n := fun v => !(U v)
def top (n : Nat) : Shore n := fun _ => true
def bottom (n : Nat) : Shore n := fun _ => false

def Lattice {n : Nat} (C : Shore n → Prop) : Prop :=
  ∀ U W, C U → C W → C (meet U W) ∧ C (join U W)

def Submodular {n : Nat} (C : Shore n → Prop) (f : Shore n → Int) : Prop :=
  ∀ U W, C U → C W → f (meet U W) + f (join U W) ≤ f U + f W

/-- The modulo-two modular identity, written as a Boolean equation. -/
def ModularParity {n : Nat} (P : Shore n → Bool) : Prop :=
  ∀ U W, xor (P (meet U W)) (P (join U W)) = xor (P U) (P W)

theorem subset_refl {n : Nat} (U : Shore n) : subset U U := fun _ h => h

theorem subset_trans {n : Nat} {U W X : Shore n} (hUW : subset U W)
    (hWX : subset W X) : subset U X := fun v h => hWX v (hUW v h)

theorem subset_antisymm {n : Nat} {U W : Shore n} (hUW : subset U W)
    (hWU : subset W U) : U = W := by
  funext v
  have h₁ := hUW v
  have h₂ := hWU v
  cases hu : U v <;> cases hw : W v <;> simp_all

theorem meet_subset_left {n : Nat} (U W : Shore n) : subset (meet U W) U := by
  intro v hv
  unfold meet at hv
  cases hu : U v <;> cases hw : W v <;> simp_all

theorem meet_subset_right {n : Nat} (U W : Shore n) : subset (meet U W) W := by
  intro v hv
  unfold meet at hv
  cases hu : U v <;> cases hw : W v <;> simp_all

theorem subset_join_left {n : Nat} (U W : Shore n) : subset U (join U W) := by
  intro v hv
  simp [join, hv]

theorem subset_join_right {n : Nat} (U W : Shore n) : subset W (join U W) := by
  intro v hv
  simp [join, hv]

theorem meet_eq_left {n : Nat} {U W : Shore n} (h : subset U W) : meet U W = U := by
  funext v
  have hv := h v
  cases hu : U v <;> cases hw : W v <;> simp_all [meet]

theorem meet_comm {n : Nat} (U W : Shore n) : meet U W = meet W U := by
  funext v
  exact Bool.and_comm _ _

theorem meet_assoc {n : Nat} (U W X : Shore n) : meet (meet U W) X = meet U (meet W X) := by
  funext v
  exact Bool.and_assoc _ _ _

theorem join_assoc {n : Nat} (U W X : Shore n) : join (join U W) X = join U (join W X) := by
  funext v
  exact Bool.or_assoc _ _ _

theorem meet_distributes_join {n : Nat} (U W X : Shore n) :
    meet U (join W X) = join (meet U W) (meet U X) := by
  funext v
  cases hu : U v <;> cases hw : W v <;> cases hx : X v <;> simp [meet, join, hu, hw, hx]

theorem meet_top {n : Nat} (U : Shore n) : meet U (top n) = U := by
  funext v
  simp [meet, top]

theorem meet_idem {n : Nat} (U : Shore n) : meet U U = U := by
  funext v
  simp [meet]

theorem join_bottom {n : Nat} (U : Shore n) : join U (bottom n) = U := by
  funext v
  simp [join, bottom]

theorem complement_complement {n : Nat} (U : Shore n) : complement (complement U) = U := by
  funext v
  simp [complement]

theorem complement_meet {n : Nat} (U W : Shore n) :
    complement (meet U W) = join (complement U) (complement W) := by
  funext v
  cases hu : U v <;> cases hw : W v <;> simp [complement, meet, join, hu, hw]

theorem complement_join {n : Nat} (U W : Shore n) :
    complement (join U W) = meet (complement U) (complement W) := by
  funext v
  cases hu : U v <;> cases hw : W v <;> simp [complement, meet, join, hu, hw]

/-- Cardinality is strict for proper Boolean-shore inclusion. -/
theorem eq_of_subset_card_le {n : Nat} {U W : Shore n} (hUW : subset U W)
    (hc : (selectedVertices W).length ≤ (selectedVertices U).length) : U = W := by
  have he : (selectedVertices W).filter U = selectedVertices U := by
    unfold selectedVertices
    rw [List.filter_filter]
    congr 1
    funext v
    have hv := hUW v
    cases hu : U v <;> cases hw : W v <;> simp_all
  have hl : ((selectedVertices W).filter U).length = (selectedVertices W).length := by
    rw [he]
    have hh := List.length_filter_le U (selectedVertices W)
    rw [he] at hh
    omega
  have hf := List.length_filter_eq_length_iff.mp hl
  apply subset_antisymm hUW
  intro v hv
  exact hf v ((mem_selectedVertices W v).mpr hv)

private theorem finite_max_card {n : Nat} (D : Shore n → Prop)
    (hne : ∃ U, D U) : ∃ U, D U ∧ ∀ W, D W →
      (selectedVertices W).length ≤ (selectedVertices U).length := by
  classical
  let xs := (allShores n).filter (fun U => decide (D U))
  have hm (U : Shore n) : U ∈ xs ↔ D U := by simp [xs, mem_allShores]
  have hxs : xs ≠ [] := by
    obtain ⟨U, hU⟩ := hne
    intro he
    have hu := (hm U).mpr hU
    simp [he] at hu
  cases hr : finiteArgmax (fun U => ((selectedVertices U).length : Rat)) xs with
  | none => exact False.elim (hxs ((finiteArgmax_none_iff _ xs).mp hr))
  | some U =>
    refine ⟨U, (hm U).mp (finiteArgmax_mem _ xs U hr), ?_⟩
    intro W hW
    have h := finiteArgmax_dominates _ xs U hr W ((hm W).mpr hW)
    exact Rat.natCast_le_natCast.mp h

/-- A nonempty finite family has an inclusion-maximal member above any given one. -/
theorem maximal_extension {n : Nat} (D : Shore n → Prop) (U : Shore n) (hU : D U) :
    ∃ W, D W ∧ subset U W ∧ ∀ X, D X → subset W X → X = W := by
  obtain ⟨W, hW, hmax⟩ := finite_max_card (fun X => D X ∧ subset U X)
    ⟨U, hU, subset_refl U⟩
  refine ⟨W, hW.1, hW.2, ?_⟩
  intro X hX hWX
  exact (eq_of_subset_card_le hWX
    (hmax X ⟨hX, subset_trans hW.2 hWX⟩)).symm

/-- Nonempty intersection and union folds; the empty intersection is the full shore. -/
def intersection {n : Nat} : List (Shore n) → Shore n
  | [] => top n
  | U :: us => meet U (intersection us)

def union {n : Nat} : List (Shore n) → Shore n
  | [] => bottom n
  | U :: us => join U (union us)

theorem intersection_singleton {n : Nat} (U : Shore n) : intersection [U] = U :=
  meet_top U

theorem union_singleton {n : Nat} (U : Shore n) : union [U] = U := join_bottom U

theorem union_membership {n : Nat} (us : List (Shore n)) (v : Fin n) :
    union us v = true ↔ ∃ U ∈ us, U v = true := by
  induction us with
  | nil => simp [union, bottom]
  | cons U us ih => simp [union, join, ih]

theorem parity_union_of_three {n : Nat} {P : Shore n → Bool} (hp : ModularParity P)
    (U W : Shore n) (q : Bool) (hU : P U = q) (hW : P W = q)
    (hm : P (meet U W) = q) : P (join U W) = q := by
  have h := hp U W
  rw [hU, hW, hm] at h
  cases q <;> cases hx : P (join U W) <;> simp_all

/-- Finite inclusion-exclusion modulo two, proved by distributive induction. -/
theorem parity_of_union_from_intersections {n : Nat} {P : Shore n → Bool}
    (hp : ModularParity P) (us : List (Shore n)) (hne : us ≠ []) (q : Bool)
    (h : ∀ vs : List (Shore n), vs ≠ [] → (∀ X ∈ vs, X ∈ us) →
      P (intersection vs) = q) : P (union us) = q := by
  have aux : ∀ xs : List (Shore n), xs ≠ [] → ∀ D : Shore n,
      (∀ ys : List (Shore n), ys ≠ [] → (∀ X ∈ ys, X ∈ xs) →
        P (meet D (intersection ys)) = q) → P (meet D (union xs)) = q := by
    intro xs
    induction xs with
    | nil => intro hn; exact False.elim (hn rfl)
    | cons X xs ih =>
      intro _ D hh
      cases xs with
      | nil =>
        have hx := hh [X] (by simp) (by simp)
        simpa [intersection_singleton, union_singleton] using hx
      | cons Y ys =>
        have htail (Z : Shore n) (hz : Z ∈ Y :: ys) : Z ∈ X :: Y :: ys := by simp [hz]
        have hx : P (meet D X) = q := by
          have hxx := hh [X] (by simp) (by simp)
          simpa [intersection_singleton] using hxx
        have hy : P (meet D (union (Y :: ys))) = q :=
          ih (by simp) D (fun zs hn hz => hh zs hn (fun Z hZ => htail Z (hz Z hZ)))
        have hxy : P (meet (meet D X) (union (Y :: ys))) = q := by
          apply ih (by simp) (meet D X)
          intro zs hn hz
          have hz' := hh (X :: zs) (by simp) (by
            intro Z hZ
            rcases List.mem_cons.mp hZ with rfl | hZ
            · simp
            · exact htail Z (hz Z hZ))
          simpa [intersection, meet_assoc] using hz'
        have hmeet : meet (meet D X) (meet D (union (Y :: ys))) =
            meet (meet D X) (union (Y :: ys)) := by
          funext v
          cases hd : D v <;> cases hx : X v <;> cases hy : union (Y :: ys) v <;>
            simp [meet, hd, hx, hy]
        have hz := parity_union_of_three hp (meet D X) (meet D (union (Y :: ys))) q hx hy
          (by rw [hmeet]; exact hxy)
        rw [← meet_distributes_join] at hz
        exact hz
  have ht : ∀ ys : List (Shore n), ys ≠ [] → (∀ X ∈ ys, X ∈ us) →
      P (meet (top n) (intersection ys)) = q := by
    intro ys hn hy
    rw [meet_comm, meet_top]
    exact h ys hn hy
  have hu := aux us hne (top n) ht
  simpa only [meet_comm (top n), meet_top] using hu


/-- Proper subshores in the lattice below a fixed objective threshold. -/
def LowSet {n : Nat} (C : Shore n → Prop) (f : Shore n → Int)
    (S : Shore n) (K : Int) (X : Shore n) : Prop :=
  C X ∧ subset X S ∧ X ≠ S ∧ f X ≤ K

def MaxLowSet {n : Nat} (C : Shore n → Prop) (f : Shore n → Int)
    (S : Shore n) (K : Int) (X : Shore n) : Prop :=
  LowSet C f S K X ∧ ∀ Y, LowSet C f S K Y → subset X Y → Y = X

private theorem join_subset {n : Nat} {U W S : Shore n}
    (hu : subset U S) (hw : subset W S) : subset (join U W) S := by
  intro v hv
  have hh : U v = true ∨ W v = true := Bool.or_eq_true_iff.mp hv
  exact hh.elim (hu v) (hw v)

/-- Intersecting a low set with a maximal low set stays below the threshold. -/
theorem low_intersection_maximal {n : Nat} {C : Shore n → Prop} {f : Shore n → Int}
    (hC : Lattice C) (hf : Submodular C f) (S : Shore n) (K : Int)
    (hKS : K ≤ f S) (D T : Shore n) (hD : LowSet C f S K D)
    (hT : MaxLowSet C f S K T) : LowSet C f S K (meet D T) := by
  have hlat := hC D T hD.1 hT.1.1
  have hsub := subset_trans (meet_subset_right D T) hT.1.2.1
  have hproper : meet D T ≠ S := by
    intro he
    have hST : subset S T := he ▸ meet_subset_right D T
    exact hT.1.2.2.1 (subset_antisymm hT.1.2.1 hST)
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
          ⟨hlat.2, join_subset hD.2.1 hT.1.2.1, he, by omega⟩
        have heq := hT.2 (join D T) hlow (subset_join_right D T)
        have hDT' : subset D T := heq ▸ subset_join_left D T
        exact hDT hDT'
    have hsm := hf D T hD.1 hT.1.1
    have hd := hD.2.2.2
    have ht := hT.1.2.2.2
    omega

/-- Every nonempty intersection of maximal low proper subshores is low. -/
theorem maximal_low_intersections {n : Nat} {C : Shore n → Prop} {f : Shore n → Int}
    (hC : Lattice C) (hf : Submodular C f) (S : Shore n) (K : Int)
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
theorem threshold_inside_witness {n : Nat} {C : Shore n → Prop} {f : Shore n → Int}
    {P : Shore n → Bool} (hC : Lattice C) (hf : Submodular C f)
    (hp : ModularParity P) (S : Shore n) (K : Int) (hKS : K ≤ f S)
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
      exact hbad ⟨X, ⟨hX, hXS, hproper, by omega⟩, hXa⟩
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
    apply subset_antisymm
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

/-- GR Lemma 14, specialized to integral objectives and modular parity. -/
theorem strict_inside_witness {n : Nat} {C : Shore n → Prop} {f : Shore n → Int}
    {P : Shore n → Bool} (hC : Lattice C) (hf : Submodular C f)
    (hp : ModularParity P) (S : Shore n) (hne : ∃ a, S a = true)
    (hminimal : ∀ X, C X → P X = P S → subset X S → f X ≤ f S → X = S) :
    ∃ a, S a = true ∧ ∀ X, C X → subset X S → X ≠ S → X a = true → f S < f X := by
  apply threshold_inside_witness hC hf hp S (f S) (Int.le_refl _) hne
  intro X hX heq
  exact hX.2.2.1 (hminimal X hX.1 heq hX.2.1 hX.2.2.2)

/-- GR Lemma 11 follows from the threshold f(S)-1 for an integer objective. -/
theorem weak_inside_witness {n : Nat} {C : Shore n → Prop} {f : Shore n → Int}
    {P : Shore n → Bool} (hC : Lattice C) (hf : Submodular C f)
    (hp : ModularParity P) (S : Shore n) (hne : ∃ a, S a = true)
    (hmin : ∀ X, C X → P X = P S → f S ≤ f X) :
    ∃ a, S a = true ∧ ∀ X, C X → subset X S → X a = true → f S ≤ f X := by
  have hw : ∀ X, LowSet C f S (f S - 1) X → P X ≠ P S := by
    intro X hX hpX
    have hm := hmin X hX.1 hpX
    have hb := hX.2.2.2
    omega
  obtain ⟨a, ha, hbound⟩ := threshold_inside_witness hC hf hp S (f S - 1) (by omega) hne hw
  refine ⟨a, ha, ?_⟩
  intro X hX hXS hXa
  by_cases heq : X = S
  · subst X
    exact Int.le_refl _
  · have h := hbound X hX hXS heq hXa
    omega

theorem complement_subset {n : Nat} {U W : Shore n} (h : subset U W) :
    subset (complement W) (complement U) := by
  intro v hv
  have hh := h v
  cases hu : U v <;> cases hw : W v <;> simp_all [complement]

theorem lattice_complement {n : Nat} {C : Shore n → Prop} (hC : Lattice C) :
    Lattice (fun U => C (complement U)) := by
  intro U W hU hW
  have h := hC (complement U) (complement W) hU hW
  exact ⟨by change C (complement (meet U W)); rw [complement_meet]; exact h.2,
    by change C (complement (join U W)); rw [complement_join]; exact h.1⟩

theorem submodular_complement {n : Nat} {C : Shore n → Prop} {f : Shore n → Int}
    (hf : Submodular C f) :
    Submodular (fun U => C (complement U)) (fun U => f (complement U)) := by
  intro U W hU hW
  have h := hf (complement U) (complement W) hU hW
  change f (complement (meet U W)) + f (complement (join U W)) ≤
    f (complement U) + f (complement W)
  rw [complement_meet, complement_join]
  omega

theorem modular_parity_complement {n : Nat} {P : Shore n → Bool}
    (hp : ModularParity P) : ModularParity (fun U => P (complement U)) := by
  intro U W
  have h := hp (complement U) (complement W)
  change xor (P (complement (meet U W))) (P (complement (join U W))) =
    xor (P (complement U)) (P (complement W))
  rw [complement_meet, complement_join]
  rw [Bool.xor_comm]
  exact h

/-- GR Lemma 13, obtained by applying the weak inside witness to complements. -/
theorem weak_outside_witness {n : Nat} {C : Shore n → Prop} {f : Shore n → Int}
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

/-- The ordinary subproblem fixing one more inside vertex and one more outside vertex. -/
def ForcedPair {n : Nat} (C : Shore n → Prop) (a b : Fin n) (U : Shore n) : Prop :=
  C U ∧ U a = true ∧ U b = false

def LeastMinimizer {n : Nat} (C : Shore n → Prop) (f : Shore n → Int)
    (S : Shore n) : Prop :=
  C S ∧ (∀ W, C W → f S ≤ f W) ∧
    (∀ W, C W → f W = f S → subset S W)

/--
The separating pair exists for every inclusion-minimal optimum of a modular
parity class in a finite lattice. This proves the coverage step of GR Theorem 2;
no oracle coverage hypothesis is assumed.
-/
theorem least_minimizer_for_some_pair {n : Nat} {C : Shore n → Prop}
    {f : Shore n → Int} {P : Shore n → Bool} (hC : Lattice C)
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
        omega
    have hj := hout (join S W) hl.2 (subset_join_left S W)
      (by simp [join, hb, hW.2.2])
    have hs := hf S W hS hW.1
    omega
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
      omega
    exact he ▸ meet_subset_right S W

/-- Terminal cardinality is a modular set function over natural numbers. -/
theorem terminal_count_modular {n : Nat} (T U W : Shore n) :
    terminalCount T (meet U W) + terminalCount T (join U W) =
      terminalCount T U + terminalCount T W := by
  have aux (xs : List (Fin n)) :
      ((xs.filter (meet U W)).filter T).length +
        ((xs.filter (join U W)).filter T).length =
      ((xs.filter U).filter T).length + ((xs.filter W).filter T).length := by
    induction xs with
    | nil => simp
    | cons v vs ih =>
      cases hu : U v <;> cases hw : W v <;> cases ht : T v <;>
        simp [meet, join, hu, hw, ht] at * <;> omega
  exact aux (List.finRange n)

def terminalParity {n : Nat} (T : Shore n) (U : Shore n) : Bool :=
  decide (terminalCount T U % 2 = 1)

/-- Actual terminal parity satisfies the hypothesis used by the GR proof. -/
theorem terminal_parity_modular {n : Nat} (T : Shore n) :
    ModularParity (terminalParity T) := by
  intro U W
  have hc := terminal_count_modular T U W
  have hm := Nat.mod_lt (terminalCount T (meet U W)) (by decide : 0 < 2)
  have hj := Nat.mod_lt (terminalCount T (join U W)) (by decide : 0 < 2)
  have hu := Nat.mod_lt (terminalCount T U) (by decide : 0 < 2)
  have hw := Nat.mod_lt (terminalCount T W) (by decide : 0 < 2)
  by_cases ha : terminalCount T (meet U W) % 2 = 1 <;>
    by_cases hb : terminalCount T (join U W) % 2 = 1 <;>
    by_cases hc : terminalCount T U % 2 = 1 <;>
    by_cases hd : terminalCount T W % 2 = 1 <;>
    simp only [terminalParity, ha, hb, hc, hd, decide_true, decide_false,
      Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] <;> omega

/-- The non-parity part of an atomic family, retained as the base lattice. -/
def ForcedFamily {n : Nat} (I O : List (Fin n)) (U : Shore n) : Prop :=
  (∀ v ∈ I, U v = true) ∧ (∀ v ∈ O, U v = false)

theorem forced_family_lattice {n : Nat} (I O : List (Fin n)) :
    Lattice (ForcedFamily I O) := by
  intro U W hU hW
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro v hv
    simp [meet, hU.1 v hv, hW.1 v hv]
  · intro v hv
    simp [meet, hU.2 v hv, hW.2 v hv]
  · intro v hv
    simp [join, hU.1 v hv, hW.1 v hv]
  · intro v hv
    simp [join, hU.2 v hv, hW.2 v hv]

theorem atomic_family_iff_forced_parity {n : Nat} (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (U : Shore n) :
    AtomicFamily T odd I O U ↔ ForcedFamily I O U ∧ terminalParity T U = odd := by
  have hmod := Nat.mod_lt (terminalCount T U) (by decide : 0 < 2)
  constructor
  · rintro ⟨hi, ho, hp⟩
    refine ⟨⟨hi, ho⟩, ?_⟩
    cases odd <;> simp_all [terminalParity]
  · rintro ⟨⟨hi, ho⟩, hp⟩
    refine ⟨hi, ho, ?_⟩
    cases odd <;> simp [terminalParity] at hp ⊢ <;> omega

/-- The actual nonnegative-capacity cut function, viewed as an integer objective. -/
def cutObjective {n : Nat} (es : List (Cut.Edge (Fin n))) (U : Shore n) : Int :=
  Cut.capacity es U

theorem cut_objective_submodular {n : Nat} (es : List (Cut.Edge (Fin n)))
    (C : Shore n → Prop) : Submodular C (cutObjective es) := by
  intro U W _ _
  have h := Cut.capacity_submodular es U W
  change (Cut.capacity es (meet U W) : Int) + Cut.capacity es (join U W) ≤
    Cut.capacity es U + Cut.capacity es W
  unfold meet join
  omega

private theorem finite_list_minimum {α : Type} (f : α → Int) (xs : List α)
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
        · exact Int.le_refl _
        · exact Int.le_trans hx (hbest y hy)
      · refine ⟨b, by simp [hb], ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact hbest y hy

/-- Every nonempty finite shore family has an objective minimizer. -/
theorem finite_minimum {n : Nat} (D : Shore n → Prop) (f : Shore n → Int)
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

/-- A minimum can be chosen inclusion-minimal, with no tie-breaking hypothesis. -/
theorem minimal_optimum_exists {n : Nat} (C : Shore n → Prop)
    (f : Shore n → Int) (P : Shore n → Bool) (q : Bool)
    (hne : ∃ U, C U ∧ P U = q) :
    ∃ S, C S ∧ P S = q ∧
      (∀ X, C X → P X = q → f S ≤ f X) ∧
      (∀ X, C X → P X = q → subset X S → f X ≤ f S → X = S) := by
  obtain ⟨U, hU, hbest⟩ := finite_minimum (fun X => C X ∧ P X = q) f hne
  obtain ⟨S, hS, hcard⟩ := finite_minimum
    (fun X => C X ∧ P X = q ∧ f X = f U)
    (fun X => (selectedVertices X).length) ⟨U, hU.1, hU.2, rfl⟩
  refine ⟨S, hS.1, hS.2.1, ?_, ?_⟩
  · intro X hX hpX
    rw [hS.2.2]
    exact hbest X ⟨hX, hpX⟩
  · intro X hX hpX hXS hcost
    have hl := hbest X ⟨hX, hpX⟩
    have he : f X = f U := by omega
    have hc := hcard X ⟨hX, hpX, he⟩
    exact eq_of_subset_card_le hXS (by omega)

/-- Least ordinary minimizers are unique as shores, including equal-value ties. -/
theorem least_minimizer_unique {n : Nat} {C : Shore n → Prop} {f : Shore n → Int}
    {U W : Shore n} (hU : LeastMinimizer C f U) (hW : LeastMinimizer C f W) : U = W := by
  have hu := hU.2.1 W hW.1
  have hw := hW.2.1 U hU.1
  have he : f W = f U := by omega
  exact subset_antisymm (hU.2.2 W hW.1 he) (hW.2.2 U hU.1 he.symm)

/-- Complete finite-lattice GR closure, including existence of a minimal optimum. -/
theorem parity_optimum_is_pair_minimum {n : Nat} {C : Shore n → Prop}
    {f : Shore n → Int} {P : Shore n → Bool} (hC : Lattice C)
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

/--
Concrete parity-cut closure for the manuscript's atomic forced shore family.
Fixed source and sink membership are retained throughout the ordinary subproblems.
-/
theorem atomic_cut_optimum_is_pair_minimum {n : Nat}
    (es : List (Cut.Edge (Fin n))) (T : Shore n) (odd : Bool)
    (I O : List (Fin n)) (source sink : Fin n) (hi : source ∈ I) (ho : sink ∈ O)
    (hne : ∃ U, AtomicFamily T odd I O U) :
    ∃ S a b, AtomicFamily T odd I O S ∧
      LeastMinimizer (ForcedPair (ForcedFamily I O) a b) (cutObjective es) S ∧
      (∀ X, AtomicFamily T odd I O X → cutObjective es S ≤ cutObjective es X) := by
  have hsep : ∀ U, ForcedFamily I O U →
      (∃ a, U a = true) ∧ (∃ b, U b = false) := by
    intro U hU
    exact ⟨⟨source, hU.1 source hi⟩, ⟨sink, hU.2 sink ho⟩⟩
  have hne' : ∃ U, ForcedFamily I O U ∧ terminalParity T U = odd := by
    obtain ⟨U, hU⟩ := hne
    exact ⟨U, (atomic_family_iff_forced_parity T odd I O U).mp hU⟩
  obtain ⟨S, a, b, hS, hpS, hleast, hmin⟩ := parity_optimum_is_pair_minimum
    (forced_family_lattice I O) (cut_objective_submodular es (ForcedFamily I O))
    (terminal_parity_modular T) odd hsep hne'
  refine ⟨S, a, b, (atomic_family_iff_forced_parity T odd I O S).mpr ⟨hS, hpS⟩,
    hleast, ?_⟩
  intro X hX
  have hx := (atomic_family_iff_forced_parity T odd I O X).mp hX
  exact hmin X hx.1 hx.2

/--
Interface of an ordinary cut solver, including the least-source-shore convention.
This contract contains no assertion about parity coverage; coverage is proved below.
-/
def OrdinaryOracleSpec {n : Nat} (C : Shore n → Prop) (f : Shore n → Int)
    (oracle : Fin n → Fin n → Option (Shore n)) : Prop :=
  ∀ a b, (oracle a b = none ↔ ¬ ∃ U, ForcedPair C a b U) ∧
    (∀ U, oracle a b = some U → LeastMinimizer (ForcedPair C a b) f U)

/-- Exact ordered-pair call list; every pair of contracted vertices is included. -/
def orderedPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun a => (List.finRange n).map (fun b => (a, b)))

theorem mem_ordered_pairs {n : Nat} (a b : Fin n) : (a, b) ∈ orderedPairs n := by
  simp [orderedPairs]

theorem ordered_pairs_length (n : Nat) : (orderedPairs n).length = n * n := by
  have aux (xs : List (Fin n)) :
      (xs.flatMap (fun a => (List.finRange n).map (fun b => (a, b)))).length =
        xs.length * n := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  simpa [orderedPairs] using aux (List.finRange n)

def pairCandidates {n : Nat} (oracle : Fin n → Fin n → Option (Shore n)) :
    List (Shore n) := (orderedPairs n).filterMap (fun p => oracle p.1 p.2)

def parityCandidates {n : Nat} (oracle : Fin n → Fin n → Option (Shore n))
    (P : Shore n → Bool) (q : Bool) : List (Shore n) :=
  (pairCandidates oracle).filter (fun U => P U == q)

theorem mem_pair_candidates {n : Nat} (oracle : Fin n → Fin n → Option (Shore n))
    (U : Shore n) : U ∈ pairCandidates oracle ↔ ∃ a b, oracle a b = some U := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, _, ho⟩ := List.mem_filterMap.mp h
    exact ⟨a, b, ho⟩
  · rintro ⟨a, b, ho⟩
    exact List.mem_filterMap.mpr ⟨(a, b), mem_ordered_pairs a b, ho⟩

theorem mem_parity_candidates {n : Nat} (oracle : Fin n → Fin n → Option (Shore n))
    (P : Shore n → Bool) (q : Bool) (U : Shore n) :
    U ∈ parityCandidates oracle P q ↔ (∃ a b, oracle a b = some U) ∧ P U = q := by
  simp [parityCandidates, mem_pair_candidates]

/-- The reduction produces no more than n squared ordinary solutions. -/
theorem parity_candidates_length_le {n : Nat}
    (oracle : Fin n → Fin n → Option (Shore n)) (P : Shore n → Bool) (q : Bool) :
    (parityCandidates oracle P q).length ≤ n * n := by
  have h₁ := List.length_filter_le (fun U => P U == q) (pairCandidates oracle)
  have h₂ := List.length_filterMap_le (fun p : Fin n × Fin n => oracle p.1 p.2) (orderedPairs n)
  rw [ordered_pairs_length] at h₂
  exact Nat.le_trans h₁ h₂

/-- All retained ordinary solutions are feasible for the requested parity family. -/
theorem parity_candidates_sound {n : Nat} {C : Shore n → Prop} {f : Shore n → Int}
    {oracle : Fin n → Fin n → Option (Shore n)} (hspec : OrdinaryOracleSpec C f oracle)
    (P : Shore n → Bool) (q : Bool) (U : Shore n)
    (hU : U ∈ parityCandidates oracle P q) : C U ∧ P U = q := by
  obtain ⟨⟨a, b, hsolve⟩, hpU⟩ := (mem_parity_candidates oracle P q U).mp hU
  exact ⟨((hspec a b).2 U hsolve).1.1, hpU⟩

/--
The all-pairs ordinary-cut reduction contains a true parity optimum whenever
one exists. Its coverage follows from the separating-pair proof above.
-/
theorem parity_candidates_complete {n : Nat} {C : Shore n → Prop}
    {f : Shore n → Int} {P : Shore n → Bool} {oracle : Fin n → Fin n → Option (Shore n)}
    (hC : Lattice C) (hf : Submodular C f) (hp : ModularParity P)
    (hspec : OrdinaryOracleSpec C f oracle) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false))
    (hne : ∃ U, C U ∧ P U = q) :
    ∃ S ∈ parityCandidates oracle P q, ∀ X, C X → P X = q → f S ≤ f X := by
  obtain ⟨S, a, b, _, hpS, hleast, hmin⟩ :=
    parity_optimum_is_pair_minimum hC hf hp q hseparated hne
  cases ho : oracle a b with
  | none => exact False.elim (((hspec a b).1.mp ho) ⟨S, hleast.1⟩)
  | some W =>
    have he : S = W := least_minimizer_unique hleast ((hspec a b).2 W ho)
    subst W
    exact ⟨S, (mem_parity_candidates oracle P q S).mpr ⟨⟨a, b, ho⟩, hpS⟩, hmin⟩

/-- Executable integer-valued argmin over the polynomial candidate list. -/
def integerArgmin {α : Type} (f : α → Int) : List α → Option α
  | [] => none
  | a :: xs => match integerArgmin f xs with
    | none => some a
    | some b => if f a ≤ f b then some a else some b

theorem integer_argmin_none_iff {α : Type} (f : α → Int) (xs : List α) :
    integerArgmin f xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [integerArgmin]
  | cons a xs =>
    simp only [integerArgmin]
    split
    · simp
    · split <;> simp

theorem integer_argmin_mem {α : Type} (f : α → Int) (xs : List α)
    (a : α) (h : integerArgmin f xs = some a) : a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [integerArgmin] at h
  | cons b bs ih =>
    simp only [integerArgmin] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · rename_i c hc
      split at h
      · cases h
        exact List.mem_cons_self
      · cases h
        exact List.mem_cons_of_mem b (ih _ hc)

theorem integer_argmin_le {α : Type} (f : α → Int) (xs : List α)
    (a : α) (h : integerArgmin f xs = some a) : ∀ x ∈ xs, f a ≤ f x := by
  induction xs generalizing a with
  | nil => simp [integerArgmin] at h
  | cons b bs ih =>
    simp only [integerArgmin] at h
    split at h
    · rename_i hn
      cases h
      have hbs : bs = [] := (integer_argmin_none_iff f bs).mp hn
      subst bs
      simp
    · rename_i c hc
      split at h
      · rename_i hbc
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with hxb | hxs
        · subst x
          exact Int.le_refl _
        · exact Int.le_trans hbc (ih c hc x hxs)
      · rename_i hbc
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with hxb | hxs
        · subst x
          omega
        · exact ih _ hc x hxs

/-- Full parity oracle: ordinary pair calls, parity filtering, and exact final selection. -/
def parityOracle {n : Nat} (f : Shore n → Int)
    (oracle : Fin n → Fin n → Option (Shore n)) (P : Shore n → Bool) (q : Bool) :
    Option (Shore n) := integerArgmin f (parityCandidates oracle P q)

theorem parity_candidates_empty_iff {n : Nat} {C : Shore n → Prop}
    {f : Shore n → Int} {P : Shore n → Bool} {oracle : Fin n → Fin n → Option (Shore n)}
    (hC : Lattice C) (hf : Submodular C f) (hp : ModularParity P)
    (hspec : OrdinaryOracleSpec C f oracle) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false)) :
    parityCandidates oracle P q = [] ↔ ¬ ∃ U, C U ∧ P U = q := by
  constructor
  · intro he hne
    obtain ⟨S, hS, _⟩ := parity_candidates_complete hC hf hp hspec q hseparated hne
    simp [he] at hS
  · intro hn
    cases he : parityCandidates oracle P q with
    | nil => rfl
    | cons U us =>
      have hm : U ∈ parityCandidates oracle P q := by simp [he]
      exact False.elim (hn ⟨U, parity_candidates_sound hspec P q U hm⟩)

theorem parity_oracle_none_iff {n : Nat} {C : Shore n → Prop}
    {f : Shore n → Int} {P : Shore n → Bool} {oracle : Fin n → Fin n → Option (Shore n)}
    (hC : Lattice C) (hf : Submodular C f) (hp : ModularParity P)
    (hspec : OrdinaryOracleSpec C f oracle) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false)) :
    parityOracle f oracle P q = none ↔ ¬ ∃ U, C U ∧ P U = q := by
  rw [parityOracle, integer_argmin_none_iff]
  exact parity_candidates_empty_iff hC hf hp hspec q hseparated

/-- Complete exact minimization correctness for the implemented parity reduction. -/
theorem parity_oracle_some_correct {n : Nat} {C : Shore n → Prop}
    {f : Shore n → Int} {P : Shore n → Bool} {oracle : Fin n → Fin n → Option (Shore n)}
    (hC : Lattice C) (hf : Submodular C f) (hp : ModularParity P)
    (hspec : OrdinaryOracleSpec C f oracle) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false))
    (S : Shore n) (hsolve : parityOracle f oracle P q = some S) :
    C S ∧ P S = q ∧ ∀ X, C X → P X = q → f S ≤ f X := by
  have hmem := integer_argmin_mem f (parityCandidates oracle P q) S hsolve
  have hfeas := parity_candidates_sound hspec P q S hmem
  obtain ⟨W, hW, hbest⟩ := parity_candidates_complete hC hf hp hspec q hseparated ⟨S, hfeas⟩
  refine ⟨hfeas.1, hfeas.2, ?_⟩
  intro X hX hpX
  exact Int.le_trans (integer_argmin_le f (parityCandidates oracle P q) S hsolve W hW)
    (hbest X hX hpX)

end GR
end Paper2
