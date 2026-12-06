import Paper2Math.WYZRealBilinear
import Paper2.WYZRunBound
import Paper2.StandardBranchFuel

/-! The full arbitrary-real-coefficient standard Newton theorem on a fixed
binary domain. The actual loop starts at zero and retains arbitrary exact
maximizers; no root, iteration bound, or rationality premise is supplied. -/
noncomputable section
namespace Paper2Math.WYZReal
open Paper2.WYZ

variable {α : Type*}

def realResidual (c h : α → ℝ) (δ : ℝ) (x : α) : ℝ := c x-δ*h x
def realRatio (c h : α → ℝ) (x : α) : ℝ := c x/h x
def RealPositiveDenominators (D : List α) (h : α → ℝ) : Prop := ∀ x∈D,0<h x
def RealMinimizes (D : List α) (c h : α → ℝ) (δ : ℝ) (x : α) : Prop :=
  x∈D ∧ ∀ y∈D,realResidual c h δ x≤realResidual c h δ y
def RealNonterminal (D : List α) (c h : α → ℝ) (δ : ℝ) (x : α) : Prop :=
  RealMinimizes D c h δ x ∧ realResidual c h δ x<0

abbrev RealStandardState (α : Type*) := ℝ × α

inductive RealStandardRun (D : List α) (c h : α → ℝ) :
    ℝ → List (RealStandardState α) → Prop
  | nil (δ) : RealStandardRun D c h δ []
  | cons {δ x states} (nonterminal : RealNonterminal D c h δ x)
      (tail : RealStandardRun D c h (realRatio c h x) states) :
      RealStandardRun D c h δ ((δ,x)::states)

def realProgress (c h : α → ℝ) (x y : α) : ℝ := c x*h y-c y*h x

theorem real_ratio_mul (c h : α → ℝ) (x : α) (hp : 0<h x) :
    realRatio c h x*h x=c x := div_mul_cancel₀ _ (ne_of_gt hp)

theorem real_standard_decreases (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (δ : ℝ) (x : α)
    (hx : RealNonterminal D c h δ x) : realRatio c h x<δ := by
  apply (div_lt_iff₀ (hp x hx.1.1)).mpr
  have he := hx.2
  unfold realResidual at he
  linarith

theorem real_denominator_monotone (D : List α) (c h : α → ℝ)
    (δ μ : ℝ) (x y : α) (hδ : μ<δ)
    (hx : RealMinimizes D c h δ x) (hy : RealMinimizes D c h μ y) : h y≤h x := by
  have ha := hx.2 y hy.1
  have hb := hy.2 x hx.1
  have hd : 0<δ-μ := sub_pos.mpr hδ
  apply (mul_le_mul_iff_left₀ hd).mp
  unfold realResidual at ha hb
  nlinarith

theorem real_progress_positive (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (x y : α) (hx : x∈D)
    (hy : RealNonterminal D c h (realRatio c h x) y) : 0<realProgress c h x y := by
  have hpx := hp x hx
  have hratio := real_ratio_mul c h x hpx
  have hnegative : 0<realRatio c h x*h y-c y := by
    have he := hy.2
    unfold realResidual at he
    linarith
  have hprod := mul_pos hnegative hpx
  unfold realProgress
  rw [← hratio]
  nlinarith only [hprod]

theorem real_progress_step_inequality (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (x y z : α) (hx : x∈D)
    (hy : RealMinimizes D c h (realRatio c h x) y) (hz : z∈D) :
    realProgress c h y z*h x≤realProgress c h x y*(h y-h z) := by
  have hm := real_ratio_mul c h x (hp x hx)
  have ha := hy.2 z hz
  have hb := mul_le_mul_of_nonneg_right ha (le_of_lt (hp x hx))
  have hc := mul_le_mul_of_nonneg_right hb (le_of_lt (hp y hy.1))
  unfold realResidual at hc
  unfold realProgress
  rw [← hm]
  nlinarith only [hc]

theorem real_progress_monotone_algebra (a b p q r : ℝ)
    (ha : 0≤a) (hp : 0<p) (hqp : q≤p) (hr : 0≤r)
    (hstep : b*p≤a*(q-r)) : b≤a := by
  have hqr : q-r≤p := by linarith
  have hm := mul_le_mul_of_nonneg_left hqr ha
  exact le_of_mul_le_mul_right (le_trans hstep hm) hp

theorem real_two_step_halving_algebra (a b d p q r s : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hp : 0<p) (hq : 0<q)
    (hr : 0<r) (hs : 0≤s) (hqp : q≤p) (hrq : r≤q)
    (hfirst : b*p≤a*(q-r)) (hsecond : d*q≤b*(r-s)) : 2*d≤a := by
  have hba := real_progress_monotone_algebra a b p q r ha hp hqp (le_of_lt hr) hfirst
  have hdb := real_progress_monotone_algebra b d q r s hb hq hrq hs hsecond
  by_cases hsplit : q≤2*r
  · have hg : 2*(q-r)≤p := by linarith
    have hm := mul_le_mul_of_nonneg_left hg ha
    have hhalf : 2*b≤a := by
      apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith only [hm,hfirst]
    linarith
  · have hg : 2*(r-s)≤q := by linarith
    have hm := mul_le_mul_of_nonneg_left hg hb
    have hhalf : 2*d≤b := by
      apply (mul_le_mul_iff_right₀ hq).mp
      nlinarith only [hm,hsecond]
    linarith

theorem real_standard_progress_two_step_halves (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (δ : ℝ) (x y z w : α)
    (hx : RealNonterminal D c h δ x)
    (hy : RealNonterminal D c h (realRatio c h x) y)
    (hz : RealNonterminal D c h (realRatio c h y) z)
    (hw : RealNonterminal D c h (realRatio c h z) w) :
    2*realProgress c h z w≤realProgress c h x y := by
  have hxy := real_denominator_monotone D c h δ _ x y
    (real_standard_decreases D c h hp δ x hx) hx.1 hy.1
  have hyz := real_denominator_monotone D c h _ _ y z
    (real_standard_decreases D c h hp _ y hy) hy.1 hz.1
  exact real_two_step_halving_algebra _ _ _ _ _ _ _
    (le_of_lt (real_progress_positive D c h hp x y hx.1.1 hy))
    (le_of_lt (real_progress_positive D c h hp y z hy.1.1 hz))
    (hp x hx.1.1) (hp y hy.1.1) (hp z hz.1.1) (le_of_lt (hp w hw.1.1)) hxy hyz
    (real_progress_step_inequality D c h hp x y z hx.1.1 hy.1 hz.1.1)
    (real_progress_step_inequality D c h hp y z w hy.1.1 hz.1 hw.1.1)

theorem real_standard_run_progress_positive (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (δ : ℝ)
    (states : List (RealStandardState α)) (hr : RealStandardRun D c h δ states) :
    ∀ v∈adjacentMap (fun p q => realProgress c h p.2 q.2) states,0<v := by
  induction hr with
  | nil => simp [adjacentMap]
  | @cons δ x states hx ht ih =>
    cases ht with
    | nil => simp [adjacentMap]
    | @cons _ y ys hy hrest =>
      intro v hv
      rcases List.mem_cons.mp hv with he | hm
      · rw [he]
        exact real_progress_positive D c h hp x y hx.1.1 hy
      · exact ih v hm

theorem real_standard_run_progress_chain (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h) (δ : ℝ)
    (states : List (RealStandardState α)) (hr : RealStandardRun D c h δ states) :
    RealTwoStepChain (adjacentMap (fun p q => realProgress c h p.2 q.2) states) := by
  induction hr with
  | nil => trivial
  | @cons δ x states hx ht ih =>
    cases ht with
    | nil => trivial
    | @cons _ y ys hy ht' =>
      cases ht' with
      | nil => trivial
      | @cons _ z zs hz ht'' =>
        cases ht'' with
        | nil => trivial
        | @cons _ w ws hw ht''' =>
          exact ⟨real_standard_progress_two_step_halves D c h hp δ x y z w hx hy hz hw,ih⟩

def realIterationBound (M : Nat) : Nat :=
  2*Paper2.DKNV.twoStepDimensionBound (2*M*M)+2

/-- Arbitrary real fixed forms satisfy the same dimension-only standard-run
argument. No optimizer is perturbed in the real-to-rational geometric lemma. -/
theorem real_standard_run_dimension_bound (D : List α) (c h : α → ℝ)
    (hp : RealPositiveDenominators D h)
    (M : Nat) (hM : 0<M) (cs hs : List ℝ) (bits : α → List Bool)
    (hcs : cs.length=M) (hhs : hs.length=M) (hbits : ∀ x,(bits x).length=M)
    (hc : ∀ x,realBinaryDot cs (bits x)=c x)
    (hh : ∀ x,realBinaryDot hs (bits x)=h x)
    (δ : ℝ) (states : List (RealStandardState α)) (hr : RealStandardRun D c h δ states) :
    states.length+1≤realIterationBound M := by
  let weights := realBilinearWeights cs hs
  let rows := adjacentMap (fun p q : RealStandardState α =>
    realBilinearRow cs hs (bits p.2) (bits q.2)) states
  have hidentity (p q : RealStandardState α) :
      realTernaryDot weights (realBilinearRow cs hs (bits p.2) (bits q.2))=
        realProgress c h p.2 q.2 := by
    rw [show weights=realBilinearWeights cs hs from rfl,
      real_bilinear_dot_identity _ _ _ _ (hcs.trans (hbits p.2).symm)
        (hhs.trans (hbits q.2).symm) ((hbits p.2).trans (hbits q.2).symm),hc,hc,hh,hh]
    rfl
  have hvalues : rows.map (realTernaryDot weights)=
      adjacentMap (fun p q => realProgress c h p.2 q.2) states := by
    unfold rows
    rw [map_adjacent_map]
    exact adjacent_map_congr _ _ hidentity states
  have hpositive : ∀ row∈rows,0<realTernaryDot weights row := by
    intro row hrow
    have hm : realTernaryDot weights row∈rows.map (realTernaryDot weights) :=
      List.mem_map.mpr ⟨row,hrow,rfl⟩
    rw [hvalues] at hm
    exact real_standard_run_progress_positive D c h hp δ states hr _ hm
  have hchain : RealTwoStepChain (rows.map (realTernaryDot weights)) := by
    rw [hvalues]
    exact real_standard_run_progress_chain D c h hp δ states hr
  have hlength := real_two_step_sequence_length_bound (2*M*M)
    (Nat.mul_pos (Nat.mul_pos (by decide) hM) hM) weights rows
    (real_bilinear_weights_length cs hs M hcs hhs) (real_bilinear_weights_nonnegative cs hs)
    (by
      intro row hrow
      obtain ⟨p,q,rfl⟩ := mem_adjacent_map _ states row hrow
      exact real_bilinear_row_length cs hs (bits p.2) (bits q.2) M hcs hhs (hbits p.2) (hbits q.2))
    (by
      intro row hrow
      obtain ⟨p,q,rfl⟩ := mem_adjacent_map _ states row hrow
      exact real_bilinear_row_ternary cs hs (bits p.2) (bits q.2)) hpositive hchain
  have hl := adjacent_map_length_bound
    (fun p q : RealStandardState α => realBilinearRow cs hs (bits p.2) (bits q.2)) states
  change states.length≤rows.length+1 at hl
  unfold realIterationBound
  omega

def RealMaximizes (D : List α) (a b : α → ℝ) (δ : ℝ) (x : α) : Prop :=
  x∈D ∧ ∀ y∈D,a y-δ*b y≤a x-δ*b x

def RealMaxOracle (D : List α) (a b : α → ℝ) (solve : ℝ → α) : Prop :=
  ∀ δ,RealMaximizes D a b δ (solve δ)

def RealOptimalRatio (D : List α) (a b : α → ℝ) (δ : ℝ) (x : α) : Prop :=
  x∈D ∧ δ=a x/b x ∧ ∀ y∈D,a y/b y≤δ

/-- The literal standard maximization loop: one exact residual query, a zero
test, and otherwise the ratio of the selected optimizer. -/
def realMaxLoop (a b : α → ℝ) (solve : ℝ → α) : Nat → ℝ → Option (ℝ × α)
  | 0,_ => none
  | fuel+1,δ =>
    let x := solve δ
    if a x-δ*b x=0 then some (δ,x)
    else realMaxLoop a b solve fuel (a x/b x)

theorem real_max_loop_some_correct (D : List α) (a b : α → ℝ)
    (hp : RealPositiveDenominators D b) (solve : ℝ → α) (hs : RealMaxOracle D a b solve)
    (fuel : Nat) (δ : ℝ) (out : ℝ × α) (hout : realMaxLoop a b solve fuel δ=some out) :
    RealOptimalRatio D a b out.1 out.2 := by
  induction fuel generalizing δ with
  | zero => simp [realMaxLoop] at hout
  | succ fuel ih =>
    by_cases hz : a (solve δ)-δ*b (solve δ)=0
    · have he : (δ,solve δ)=out := by simpa only [realMaxLoop,hz,ite_true,Option.some.injEq] using hout
      rw [← he]
      refine ⟨(hs δ).1,?_,?_⟩
      · exact (eq_div_iff (ne_of_gt (hp _ (hs δ).1))).mpr (by linarith)
      · intro y hy
        have hh := (hs δ).2 y hy
        apply (div_le_iff₀ (hp y hy)).mpr
        linarith
    · apply ih (a (solve δ)/b (solve δ))
      simpa only [realMaxLoop,hz,ite_false] using hout

theorem real_max_loop_none_produces_run (D : List α) (a b : α → ℝ)
    (hp : RealPositiveDenominators D b) (solve : ℝ → α) (hs : RealMaxOracle D a b solve)
    (fuel : Nat) (δ : ℝ) (hn : 0≤a (solve δ)-δ*b (solve δ))
    (hout : realMaxLoop a b solve fuel δ=none) :
    ∃ states,RealStandardRun D (fun x => -a x) b (-δ) states ∧ states.length=fuel := by
  induction fuel generalizing δ with
  | zero => exact ⟨[],.nil _,rfl⟩
  | succ fuel ih =>
    by_cases hz : a (solve δ)-δ*b (solve δ)=0
    · simp [realMaxLoop,hz] at hout
    · have hnt : RealNonterminal D (fun x => -a x) b (-δ) (solve δ) := by
        refine ⟨⟨(hs δ).1,?_⟩,?_⟩
        · intro y hy
          have hh := (hs δ).2 y hy
          unfold realResidual
          linarith
        · unfold realResidual
          have hh : 0<a (solve δ)-δ*b (solve δ) := lt_of_le_of_ne hn (Ne.symm hz)
          linarith
      have hself : a (solve δ)/b (solve δ)*b (solve δ)=a (solve δ) :=
        div_mul_cancel₀ _ (ne_of_gt (hp _ (hs δ).1))
      have hn' : 0≤a (solve (a (solve δ)/b (solve δ)))-
          (a (solve δ)/b (solve δ))*b (solve (a (solve δ)/b (solve δ))) := by
        have hh := (hs (a (solve δ)/b (solve δ))).2 (solve δ) (hs δ).1
        linarith
      have he : realMaxLoop a b solve fuel (a (solve δ)/b (solve δ))=none := by
        simpa only [realMaxLoop,hz,ite_false] using hout
      obtain ⟨states,hr,hl⟩ := ih _ hn' he
      have htail : RealStandardRun D (fun x => -a x) b
          (realRatio (fun x => -a x) b (solve δ)) states := by
        simpa only [realRatio,neg_div] using hr
      exact ⟨(-δ,solve δ)::states,.cons hnt htail,by simp [hl]⟩

/-- The full printed WYZ setting: real linear coefficients, fixed binary
domain, positive denominator everywhere, positive numerator somewhere, initial
parameter zero, and any exact maximizing oracle. Its actual loop attains the
global ratio maximum within the explicit support-only bound. -/
theorem real_newton_maximization_theorem (D : List α) (a b : α → ℝ)
    (hp : RealPositiveDenominators D b) (ha : ∃ x∈D,0<a x)
    (M : Nat) (as bs : List ℝ) (bits : α → List Bool)
    (has : as.length=M) (hbs : bs.length=M) (hbits : ∀ x,(bits x).length=M)
    (hlinear_a : ∀ x,realBinaryDot as (bits x)=a x)
    (hlinear_b : ∀ x,realBinaryDot bs (bits x)=b x)
    (solve : ℝ → α) (hs : RealMaxOracle D a b solve) :
    ∃ out,realMaxLoop a b solve (realIterationBound M) 0=some out ∧
      RealOptimalRatio D a b out.1 out.2 := by
  have hM : 0<M := by
    by_contra hnot
    have hzero : M=0 := by omega
    have hempty : as=[] := List.eq_nil_of_length_eq_zero (has.trans hzero)
    obtain ⟨x,_,hx⟩ := ha
    have he := hlinear_a x
    simp only [hempty,realBinaryDot] at he
    linarith
  have hn : 0≤a (solve 0)-0*b (solve 0) := by
    obtain ⟨x,hx,hpos⟩ := ha
    have hm := (hs 0).2 x hx
    linarith
  cases hout : realMaxLoop a b solve (realIterationBound M) 0 with
  | none =>
    obtain ⟨states,hr,hl⟩ := real_max_loop_none_produces_run D a b hp solve hs _ 0 hn hout
    have hbound := real_standard_run_dimension_bound D (fun x => -a x) b hp M hM
      (as.map Neg.neg) bs bits (by simpa using has) hbs hbits
      (by intro x; rw [real_binary_dot_neg,hlinear_a]) hlinear_b _ states hr
    omega
  | some out => exact ⟨out,rfl,real_max_loop_some_correct D a b hp solve hs _ 0 out hout⟩

/-- An explicit O(M² log M) bound, with `+1` making the M=1 case meaningful. -/
theorem real_iteration_bound_rate (M : Nat) (hM : 0<M) :
    realIterationBound M≤400*M*M*(M.log2+1) := by
  by_cases hone : M=1
  · subst M
    decide
  · have hm : 2≤M := by omega
    have hb := Paper2.standard_dimension_fuel_rate M hm
    have hscale := Nat.mul_le_mul_left 2 hb
    have hlog : M.log2≤M.log2+1 := by omega
    have hscale' := Nat.mul_le_mul_left (400*M*M) hlog
    unfold realIterationBound
    nlinarith

end Paper2Math.WYZReal
