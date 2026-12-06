import Paper2.DKNVGeometricBound
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic

/-!
Real-weight extension of the proved rational ternary geometric bound.
Only finite strict inequalities are transferred to rational weights.  We do
not perturb a Newton oracle or assume that optimizer ties survive perturbation.
-/
namespace Paper2Math
namespace WYZReal

open Paper2.DKNV

def realTernaryDot : List ℝ → List Int → ℝ
  | a :: as, b :: bs => a * (b : ℝ) + realTernaryDot as bs
  | _, _ => 0

def RealGeometricChain : List ℝ → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => 2 * b ≤ a ∧ RealGeometricChain (b :: xs)

def RealTwoStepChain : List ℝ → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: xs => 2 * c ≤ a ∧ RealTwoStepChain (b :: c :: xs)

/-- An open finite system: each value is positive and each adjacent decrease
has strict slack. -/
def PositiveStrictChain : List ℝ → Prop
  | [] => True
  | [a] => 0 < a
  | a :: b :: xs => 0 < a ∧ 2 * b < a ∧ PositiveStrictChain (b :: xs)

theorem real_ternary_dot_cast (ws : List Rat) (row : List Int) :
    realTernaryDot (ws.map (fun (w : Rat) => (w : ℝ))) row = (ternaryDot ws row : ℝ) := by
  induction ws generalizing row with
  | nil => simp [realTernaryDot,ternaryDot]
  | cons w ws ih =>
    cases row with
    | nil => simp [realTernaryDot,ternaryDot]
    | cons z zs =>
      simp only [List.map_cons,realTernaryDot,ternaryDot,Rat.cast_add,Rat.cast_mul,
        Rat.cast_intCast,ih]

theorem continuous_real_ternary_dot {X : Type*} [TopologicalSpace X]
    (fs : List (X → ℝ)) (row : List Int)
    (hf : ∀ f ∈ fs, Continuous f) :
    Continuous (fun x => realTernaryDot (fs.map (fun f => f x)) row) := by
  induction fs generalizing row with
  | nil => simp only [List.map_nil,realTernaryDot]; exact continuous_const
  | cons f fs ih =>
    cases row with
    | nil => simp only [List.map_cons,realTernaryDot]; exact continuous_const
    | cons z zs =>
      simp only [List.map_cons,realTernaryDot]
      exact ((hf f List.mem_cons_self).mul continuous_const).add
        (ih zs (fun g hg => hf g (List.mem_cons_of_mem f hg)))

def nonnegativeVector (D : Nat) (x : Fin D → ℝ) : List ℝ :=
  List.ofFn (fun i => max (x i) 0)

theorem continuous_nonnegative_dot (D : Nat) (row : List Int) :
    Continuous (fun x : Fin D → ℝ => realTernaryDot (nonnegativeVector D x) row) := by
  let fs : List ((Fin D → ℝ) → ℝ) := List.ofFn (fun i x => max (x i) 0)
  have hf : ∀ f ∈ fs, Continuous f := by
    intro f h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (continuous_apply i).max continuous_const
  have hc := continuous_real_ternary_dot fs row hf
  simpa only [fs,nonnegativeVector,List.map_ofFn,Function.comp_def] using hc

theorem isOpen_positive_strict_rows (D : Nat) (rows : List (List Int)) :
    IsOpen {x : Fin D → ℝ |
      PositiveStrictChain (rows.map (realTernaryDot (nonnegativeVector D x)))} := by
  induction rows with
  | nil => simp only [List.map_nil,PositiveStrictChain,Set.ofPred_true]; exact isOpen_univ
  | cons row rows ih =>
    cases rows with
    | nil =>
      simp only [List.map_cons,List.map_nil,PositiveStrictChain]
      exact isOpen_lt continuous_const (continuous_nonnegative_dot D row)
    | cons next rest =>
      simp only [List.map_cons,PositiveStrictChain]
      exact (isOpen_lt continuous_const (continuous_nonnegative_dot D row)).inter
        ((isOpen_lt (continuous_const.mul (continuous_nonnegative_dot D next))
          (continuous_nonnegative_dot D row)).inter ih)

theorem positive_strict_chain_cast (xs : List Rat)
    (h : PositiveStrictChain (xs.map (fun (x : Rat) => (x : ℝ)))) :
    (∀ x ∈ xs, 0 < x) ∧ GeometricChain xs := by
  cases xs with
  | nil => simp [GeometricChain]
  | cons a xs =>
    cases xs with
    | nil =>
      simp only [List.map_cons,List.map_nil,PositiveStrictChain] at h
      have ha : (0 : Rat) < a := by exact_mod_cast h
      simpa only [List.mem_singleton,forall_eq,GeometricChain,and_true] using ha
    | cons b bs =>
      simp only [List.map_cons,PositiveStrictChain] at h
      have ht := positive_strict_chain_cast (b :: bs) h.2.2
      refine ⟨?_,?_,ht.2⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact_mod_cast h.1
        · exact ht.1 x hx
      · have hab : (2 : Rat) * b < a := by exact_mod_cast h.2.1
        exact le_of_lt hab
termination_by xs.length

/-- A finite open system of strict signed-dot inequalities has rational
nonnegative weights whenever it has real nonnegative weights.  Projection by
`max x 0` preserves nonnegativity even on boundary coordinates. -/
theorem rational_positive_strict_weights_exist (D : Nat) (ws : List ℝ)
    (rows : List (List Int)) (hwlen : ws.length = D)
    (hw : ∀ w ∈ ws, 0 ≤ w)
    (hchain : PositiveStrictChain (rows.map (realTernaryDot ws))) :
    ∃ qs : List Rat, qs.length = D ∧ (∀ q ∈ qs, 0 ≤ q) ∧
      (∀ row ∈ rows, 0 < ternaryDot qs row) ∧ GeometricChain (dotValues qs rows) := by
  let w : Fin D → ℝ := fun i => ws[i.val]'(by omega)
  have hwvec : nonnegativeVector D w = ws := by
    apply List.ext_getElem
    · simp only [nonnegativeVector,List.length_ofFn,hwlen]
    · intro i hi hj
      simp only [nonnegativeVector,List.getElem_ofFn,w]
      exact max_eq_left (hw _ (List.getElem_mem hj))
  have hdense : DenseRange (fun q : Fin D → Rat => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hopen⟩ := hdense.exists_mem_open (isOpen_positive_strict_rows D rows)
    ⟨w,by simpa only [Set.mem_ofPred_eq,hwvec] using hchain⟩
  let qs : List Rat := List.ofFn (fun i => max (q i) 0)
  have hqcast : qs.map (fun (a : Rat) => (a : ℝ)) =
      nonnegativeVector D (fun i => (q i : ℝ)) := by
    simp only [qs,nonnegativeVector,List.map_ofFn,Function.comp_def,Rat.cast_max,Rat.cast_zero]
  have hcast : (rows.map (ternaryDot qs)).map (fun (a : Rat) => (a : ℝ)) =
      rows.map (realTernaryDot (nonnegativeVector D (fun i => (q i : ℝ)))) := by
    rw [← hqcast,List.map_map]
    apply List.map_congr_left
    intro row _
    exact (real_ternary_dot_cast qs row).symm
  have hc : PositiveStrictChain
      ((rows.map (ternaryDot qs)).map (fun (a : Rat) => (a : ℝ))) := by
    rw [hcast]
    exact hopen
  have hp := positive_strict_chain_cast (rows.map (ternaryDot qs)) hc
  refine ⟨qs,by simp only [qs,List.length_ofFn],?_,?_,hp.2⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact le_max_right _ _
  · intro row hr
    exact hp.1 _ (List.mem_map.mpr ⟨row,hr,rfl⟩)

theorem real_positive_strict_sequence_length_bound (D : Nat) (hD : 0 < D)
    (ws : List ℝ) (rows : List (List Int)) (hwlen : ws.length = D)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hrlen : ∀ row ∈ rows, row.length = D)
    (hrternary : ∀ row ∈ rows, ∀ z ∈ row, z.natAbs ≤ 1)
    (hchain : PositiveStrictChain (rows.map (realTernaryDot ws))) :
    rows.length ≤ geometricDimensionBound D := by
  obtain ⟨qs,hqlen,hq,hqp,hqc⟩ :=
    rational_positive_strict_weights_exist D ws rows hwlen hw hchain
  exact geometric_sequence_length_bound D hD qs rows hqlen hq hrlen hrternary hqp hqc

theorem real_geometric_chain_tail (xs : List ℝ) (h : RealGeometricChain xs) :
    RealGeometricChain xs.tail := by
  cases xs with
  | nil => trivial
  | cons a xs =>
    cases xs with
    | nil => trivial
    | cons b bs => exact h.2

/-- Two successive nonstrict halvings give a strict halving, because the
later value is positive.  Splitting once therefore gives open systems. -/
theorem real_geometric_strict_alternating (xs : List ℝ)
    (hpositive : ∀ x ∈ xs, 0 < x) (h : RealGeometricChain xs) :
    PositiveStrictChain (alternateFirst xs) ∧
      PositiveStrictChain (alternateSecond xs) := by
  induction xs with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons a xs ih =>
    have ha := hpositive a List.mem_cons_self
    have ht := ih (fun x hx => hpositive x (List.mem_cons_of_mem a hx))
      (real_geometric_chain_tail (a :: xs) h)
    rw [alternate_second_cons]
    refine ⟨?_,ht.1⟩
    cases xs with
    | nil => exact ha
    | cons b bs =>
      cases bs with
      | nil => exact ha
      | cons c cs =>
        change PositiveStrictChain (a :: alternateFirst (c :: cs))
        rw [alternate_first_cons]
        refine ⟨ha,?_,?_⟩
        · have hc : 0 < c := hpositive c (by simp)
          have hab := h.1
          have hbc := h.2.1
          linarith
        · simpa only [alternate_second_cons,alternate_first_cons] using ht.2

theorem real_geometric_sequence_length_bound (D : Nat) (hD : 0 < D)
    (ws : List ℝ) (rows : List (List Int)) (hwlen : ws.length = D)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hrlen : ∀ row ∈ rows, row.length = D)
    (hrternary : ∀ row ∈ rows, ∀ z ∈ row, z.natAbs ≤ 1)
    (hpositive : ∀ row ∈ rows, 0 < realTernaryDot ws row)
    (hchain : RealGeometricChain (rows.map (realTernaryDot ws))) :
    rows.length ≤ twoStepDimensionBound D := by
  have hvals : ∀ x ∈ rows.map (realTernaryDot ws), 0 < x := by
    intro x hx
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx
    exact hpositive row hr
  have hs := real_geometric_strict_alternating (rows.map (realTernaryDot ws)) hvals hchain
  have hs₁ : PositiveStrictChain ((alternateFirst rows).map (realTernaryDot ws)) := by
    simpa only [alternate_first_map] using hs.1
  have hs₂ : PositiveStrictChain ((alternateSecond rows).map (realTernaryDot ws)) := by
    simpa only [alternate_second_map] using hs.2
  have h₁ := real_positive_strict_sequence_length_bound D hD ws (alternateFirst rows)
    hwlen hw (fun row hr => hrlen row (mem_alternate_first rows row hr))
    (fun row hr => hrternary row (mem_alternate_first rows row hr)) hs₁
  have h₂ := real_positive_strict_sequence_length_bound D hD ws (alternateSecond rows)
    hwlen hw (fun row hr => hrlen row (mem_alternate_second rows row hr))
    (fun row hr => hrternary row (mem_alternate_second rows row hr)) hs₂
  have hl := alternating_lengths rows
  unfold twoStepDimensionBound
  omega

theorem real_two_step_chain_tail (xs : List ℝ) (h : RealTwoStepChain xs) :
    RealTwoStepChain xs.tail := by
  cases xs with
  | nil => trivial
  | cons a xs =>
    cases xs with
    | nil => trivial
    | cons b xs =>
      cases xs with
      | nil => trivial
      | cons c cs => exact h.2

theorem real_alternating_geometric_chains (xs : List ℝ) (h : RealTwoStepChain xs) :
    RealGeometricChain (alternateFirst xs) ∧ RealGeometricChain (alternateSecond xs) := by
  induction xs with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons a xs ih =>
    have ht := ih (real_two_step_chain_tail (a :: xs) h)
    rw [alternate_second_cons]
    refine ⟨?_,ht.1⟩
    cases xs with
    | nil => trivial
    | cons b bs =>
      cases bs with
      | nil => trivial
      | cons c cs =>
        change RealGeometricChain (a :: alternateFirst (c :: cs))
        rw [alternate_first_cons]
        refine ⟨h.1,?_⟩
        simpa only [alternate_second_cons,alternate_first_cons] using ht.2

/-- The real-weight ternary two-step bound.  Its only hypotheses are fixed
dimension, nonnegative weights, ternary rows, positive dot values, and actual
two-step halving.  The factor two relative to the rational theorem pays for
strict slack before rational approximation. -/
theorem real_two_step_sequence_length_bound (D : Nat) (hD : 0 < D)
    (ws : List ℝ) (rows : List (List Int)) (hwlen : ws.length = D)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hrlen : ∀ row ∈ rows, row.length = D)
    (hrternary : ∀ row ∈ rows, ∀ z ∈ row, z.natAbs ≤ 1)
    (hpositive : ∀ row ∈ rows, 0 < realTernaryDot ws row)
    (hchain : RealTwoStepChain (rows.map (realTernaryDot ws))) :
    rows.length ≤ 2 * twoStepDimensionBound D := by
  have hs := real_alternating_geometric_chains (rows.map (realTernaryDot ws)) hchain
  have hs₁ : RealGeometricChain ((alternateFirst rows).map (realTernaryDot ws)) := by
    simpa only [alternate_first_map] using hs.1
  have hs₂ : RealGeometricChain ((alternateSecond rows).map (realTernaryDot ws)) := by
    simpa only [alternate_second_map] using hs.2
  have h₁ := real_geometric_sequence_length_bound D hD ws (alternateFirst rows)
    hwlen hw (fun row hr => hrlen row (mem_alternate_first rows row hr))
    (fun row hr => hrternary row (mem_alternate_first rows row hr))
    (fun row hr => hpositive row (mem_alternate_first rows row hr)) hs₁
  have h₂ := real_geometric_sequence_length_bound D hD ws (alternateSecond rows)
    hwlen hw (fun row hr => hrlen row (mem_alternate_second rows row hr))
    (fun row hr => hrternary row (mem_alternate_second rows row hr))
    (fun row hr => hpositive row (mem_alternate_second rows row hr)) hs₂
  have hl := alternating_lengths rows
  omega

end WYZReal
end Paper2Math
