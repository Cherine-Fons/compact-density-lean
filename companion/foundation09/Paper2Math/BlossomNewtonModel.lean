import Paper2Math.DKNVRealTheorem
import Paper2.UnreducedParameters

/-! Integer whole-class residual families and the exact Option-valued oracle
interface. Zero-denominator members are genuinely trivial; they are never
silently deleted from a full-family oracle call. -/
noncomputable section
namespace Paper2Math.BlossomNewton
open Paper2
open Paper2Math.WYZReal

variable {α : Type*}

structure Family (α : Type*) where
  domain : List α
  A : α → Int
  B : α → Int
  numerator_nonnegative : ∀ x ∈ domain, 0 ≤ A x
  denominator_nonnegative : ∀ x ∈ domain, 0 ≤ B x
  trivial_zero : ∀ x ∈ domain, B x = 0 → A x = 0

def positiveDomain (S : Family α) : List α := S.domain.filter (fun x => decide (0 < S.B x))

theorem mem_positive_domain (S : Family α) (x : α) :
    x ∈ positiveDomain S ↔ x ∈ S.domain ∧ 0 < S.B x := by
  simp [positiveDomain]

def realValue (p : StoredParameter) : ℝ := (p.numerator : ℝ)/(p.denominator : ℝ)

def rawResidual (S : Family α) (p : StoredParameter) (x : α) : Int :=
  p.numerator*S.B x-(p.denominator : Int)*S.A x

def realC (S : Family α) (x : α) : ℝ := -(S.A x : ℝ)
def realH (S : Family α) (x : α) : ℝ := (S.B x : ℝ)

def FullMinimizes (S : Family α) (p : StoredParameter) (x : α) : Prop :=
  x ∈ S.domain ∧ ∀ y ∈ S.domain, rawResidual S p x ≤ rawResidual S p y

/-- Exact minimization is required only at the radial-feasible query range.
No-pair is a separate flag and is equivalent to an empty full family. -/
structure Oracle (S : Family α) (base : StoredParameter) where
  solve : StoredParameter → Option α
  none_iff : ∀ p, realValue base ≤ realValue p → (solve p = none ↔ S.domain = [])
  correct : ∀ p, realValue base ≤ realValue p →
    ∀ x, solve p = some x → FullMinimizes S p x

theorem real_denominator_positive (p : StoredParameter) : 0 < (p.denominator : ℝ) := by
  exact_mod_cast p.denominator_pos

theorem real_value_mul (p : StoredParameter) :
    realValue p*(p.denominator : ℝ)=(p.numerator : ℝ) :=
  div_mul_cancel₀ _ (ne_of_gt (real_denominator_positive p))

theorem reflected_real_value (p q : StoredParameter) :
    realValue (reflectedParameter p q)=2*realValue q-realValue p := by
  have hp := ne_of_gt (real_denominator_positive p)
  have hq := ne_of_gt (real_denominator_positive q)
  unfold realValue reflectedParameter
  push_cast
  field_simp

theorem residual_clearing (S : Family α) (p : StoredParameter) (x : α) :
    (p.denominator : ℝ)*realResidual (realC S) (realH S) (-realValue p) x =
      (rawResidual S p x : ℝ) := by
  have hv := real_value_mul p
  unfold realResidual realC realH rawResidual
  push_cast
  rw [← hv]
  ring

theorem raw_negative_iff (S : Family α) (p : StoredParameter) (x : α) :
    rawResidual S p x < 0 ↔ realResidual (realC S) (realH S) (-realValue p) x < 0 := by
  have he := residual_clearing S p x
  have hd := real_denominator_positive p
  constructor
  · intro h
    have hc : (rawResidual S p x : ℝ)<0 := by exact_mod_cast h
    nlinarith only [he,hd,hc]
  · intro h
    have hc : (rawResidual S p x : ℝ)<0 := by nlinarith only [he,hd,h]
    exact_mod_cast hc

theorem raw_nonnegative_iff (S : Family α) (p : StoredParameter) (x : α) :
    0 ≤ rawResidual S p x ↔ 0 ≤ realResidual (realC S) (realH S) (-realValue p) x := by
  have hn := raw_negative_iff S p x
  constructor <;> intro h <;> by_contra hc
  · have hr := hn.mpr (lt_of_not_ge hc)
    omega
  · have hr := hn.mp (lt_of_not_ge hc)
    linarith

theorem negative_denominator_positive (S : Family α) (p : StoredParameter) (x : α)
    (hx : x ∈ S.domain) (hn : rawResidual S p x < 0) : 0 < S.B x := by
  have hb := S.denominator_nonnegative x hx
  by_contra hnot
  have hz : S.B x=0 := by omega
  have ha := S.trivial_zero x hx hz
  simp [rawResidual,hz,ha] at hn

theorem full_minimizer_positive_minimizer (S : Family α) (p : StoredParameter) (x : α)
    (hx : FullMinimizes S p x) (hb : 0 < S.B x) :
    RealMinimizes (positiveDomain S) (realC S) (realH S) (-realValue p) x := by
  refine ⟨(mem_positive_domain S x).mpr ⟨hx.1,hb⟩,?_⟩
  intro y hy
  have hm := hx.2 y ((mem_positive_domain S y).mp hy).1
  apply (mul_le_mul_iff_right₀ (real_denominator_positive p)).mp
  have he₁ := residual_clearing S p x
  have he₂ := residual_clearing S p y
  have hm' : (rawResidual S p x : ℝ) ≤ (rawResidual S p y : ℝ) := by exact_mod_cast hm
  nlinarith only [he₁,he₂,hm']

theorem positive_denominators (S : Family α) :
    RealPositiveDenominators (positiveDomain S) (realH S) := by
  intro x hx
  have hp := ((mem_positive_domain S x).mp hx).2
  unfold realH
  exact_mod_cast hp

def standardParameter (S : Family α) (x : α) (hb : 0 < S.B x) : StoredParameter where
  numerator := S.A x
  denominator := (S.B x).toNat
  denominator_pos := by omega

theorem standard_real_value (S : Family α) (x : α) (hb : 0 < S.B x) :
    realValue (standardParameter S x hb) = (S.A x : ℝ)/(S.B x : ℝ) := by
  unfold standardParameter realValue
  have he : ((S.B x).toNat : ℝ)=(S.B x : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hb))
  rw [he]

theorem standard_residual_self (S : Family α) (x : α) (hb : 0 < S.B x) :
    rawResidual S (standardParameter S x hb) x=0 := by
  unfold rawResidual standardParameter
  rw [Int.toNat_of_nonneg (le_of_lt hb)]
  ring

theorem standard_negative_real_ratio (S : Family α) (x : α) (hb : 0 < S.B x) :
    -realValue (standardParameter S x hb) = realRatio (realC S) (realH S) x := by
  rw [standard_real_value]
  simp only [realRatio,realC,realH,neg_div]

theorem ratio_le_of_residual_nonnegative (S : Family α) (p : StoredParameter) (x : α)
    (hb : 0 < S.B x) (hn : 0 ≤ rawResidual S p x) :
    (S.A x : ℝ)/(S.B x : ℝ) ≤ realValue p := by
  have h := (raw_nonnegative_iff S p x).mp hn
  apply (div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ)<(S.B x : ℝ))).mpr
  unfold realResidual realC realH at h
  linarith

structure State (S : Family α) (base : StoredParameter) where
  parameter : StoredParameter
  witness : α
  minimizes : FullMinimizes S parameter witness
  negative : rawResidual S parameter witness < 0
  feasible : realValue base ≤ realValue parameter

theorem state_positive (S : Family α) (base : StoredParameter) (st : State S base) :
    0 < S.B st.witness :=
  negative_denominator_positive S st.parameter st.witness st.minimizes.1 st.negative

theorem state_positive_domain_nonempty (S : Family α) (base : StoredParameter)
    (st : State S base) : positiveDomain S ≠ [] := by
  have hm := (mem_positive_domain S st.witness).mpr ⟨st.minimizes.1,state_positive S base st⟩
  intro he
  rw [he] at hm
  exact List.not_mem_nil hm

theorem state_real_nonterminal (S : Family α) (base : StoredParameter) (st : State S base) :
    RealNonterminal (positiveDomain S) (realC S) (realH S)
      (-realValue st.parameter) st.witness :=
  ⟨full_minimizer_positive_minimizer S st.parameter st.witness st.minimizes
    (state_positive S base st),(raw_negative_iff S st.parameter st.witness).mp st.negative⟩

theorem state_standard_increases (S : Family α) (base : StoredParameter) (st : State S base) :
    realValue st.parameter < realValue (standardParameter S st.witness (state_positive S base st)) := by
  have ht := real_standard_decreases (positiveDomain S) (realC S) (realH S)
    (positive_denominators S) (-realValue st.parameter) st.witness (state_real_nonterminal S base st)
  rw [← standard_negative_real_ratio S st.witness (state_positive S base st)] at ht
  linarith

def queryNonempty (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (p : StoredParameter) (hp : realValue base ≤ realValue p) (hne : S.domain ≠ []) :
    {x : α // FullMinimizes S p x} :=
  match he : O.solve p with
  | none => False.elim (hne ((O.none_iff p hp).mp he))
  | some x => ⟨x,O.correct p hp x he⟩

structure Answer (S : Family α) (base : StoredParameter) where
  parameter : StoredParameter
  witness : α
  member : witness ∈ S.domain
  positive : 0 < S.B witness
  attained : realValue parameter=(S.A witness : ℝ)/(S.B witness : ℝ)
  maximal : ∀ y ∈ positiveDomain S, (S.A y : ℝ)/(S.B y : ℝ) ≤ realValue parameter
  feasible : realValue base ≤ realValue parameter

end Paper2Math.BlossomNewton
