import Paper2Math.BlossomNewtonAdapter

/-! Exact bridges from the concrete full-family stored-pair adapter to the
proved real standard/accelerated finite-domain run bounds. -/
noncomputable section
namespace Paper2Math.BlossomNewton
open Paper2
open Paper2Math.WYZReal

variable {α : Type*}

theorem standard_negative_value (S : Family α) (base : StoredParameter) (st : State S base) :
    -realValue (standardOf S base st)=realRatio (realC S) (realH S) st.witness :=
  standard_negative_real_ratio S st.witness (state_positive S base st)

theorem reflection_negative_value (S : Family α) (base : StoredParameter) (st : State S base) :
    -realValue (reflectionOf S base st)=
      2*realRatio (realC S) (realH S) st.witness-(-realValue st.parameter) := by
  rw [reflectionOf,reflected_real_value,← standard_negative_value S base st]
  ring

theorem nonnegative_full_positive_witness (S : Family α) (p : StoredParameter)
    (hne : positiveDomain S ≠ []) (z : {x : α // FullMinimizes S p x})
    (hz : 0 ≤ rawResidual S p z.val) :
    ∃ y, RealMinimizes (positiveDomain S) (realC S) (realH S) (-realValue p) y ∧
      0 ≤ realResidual (realC S) (realH S) (-realValue p) y := by
  obtain ⟨y,hy,hmin⟩ := DKNVReal.finite_minimizer_exists (positiveDomain S)
    (realResidual (realC S) (realH S) (-realValue p)) hne
  refine ⟨y,⟨hy,hmin⟩,?_⟩
  apply (raw_nonnegative_iff S p y).mp
  have hcmp := z.property.2 y ((mem_positive_domain S y).mp hy).1
  omega

theorem standard_step_parameter (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st next : State S base) (he : standardStep S base O st = .advance next) :
    next.parameter=standardOf S base st := by
  dsimp only [standardStep] at he
  split at he
  · cases he
  · cases he
    rfl

theorem accelerated_step_parameter (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st next : State S base) (he : acceleratedStep S base O st = .advance next) :
    next.parameter=standardOf S base st ∨ next.parameter=reflectionOf S base st := by
  dsimp only [acceleratedStep] at he
  split at he
  · cases he
  · split at he
    · cases he
      exact Or.inr rfl
    · cases he
      exact Or.inl rfl

/-- Rejected reflected zero is covered by the nonnegative branch. Its
positive-family minimizer is an analytical witness; no extra query is made. -/
theorem accelerated_step_continues (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st next : State S base) (he : acceleratedStep S base O st = .advance next) :
    DKNVReal.Continues (positiveDomain S) (realC S) (realH S)
      (-realValue st.parameter) st.witness (-realValue next.parameter) := by
  let y := queryNonempty S base O (standardOf S base st)
    (standard_feasible S base st) (state_full_nonempty S base st)
  let z := queryNonempty S base O (reflectionOf S base st)
    (reflection_feasible S base st) (state_full_nonempty S base st)
  change (if hz : rawResidual S (standardOf S base st) y.val=0 then
      Outcome.stop (standardAnswer S base st y hz)
    else if hn : rawResidual S (reflectionOf S base st) z.val<0 then
      .advance (reflectedState S base st z hn)
    else .advance (standardState S base st y hz)) = .advance next at he
  split at he
  · cases he
  · rename_i hyzero
    have hy := state_real_nonterminal S base (standardState S base st y hyzero)
    change RealNonterminal (positiveDomain S) (realC S) (realH S)
      (-realValue (standardOf S base st)) y.val at hy
    rw [standard_negative_value] at hy
    split at he
    · rename_i hzneg
      cases he
      have hz := state_real_nonterminal S base (reflectedState S base st z hzneg)
      change RealNonterminal (positiveDomain S) (realC S) (realH S)
        (-realValue (reflectionOf S base st)) z.val at hz
      rw [reflection_negative_value] at hz
      exact ⟨y.val,z.val,hy.1,hy.2,hz.1,Or.inl ⟨hz.2,reflection_negative_value S base st⟩⟩
    · rename_i hznot
      cases he
      obtain ⟨w,hw,hwv⟩ := nonnegative_full_positive_witness S (reflectionOf S base st)
        (state_positive_domain_nonempty S base st) z (le_of_not_gt hznot)
      rw [reflection_negative_value] at hw hwv
      exact ⟨y.val,w,hy.1,hy.2,hw,Or.inr ⟨hwv,standard_negative_value S base st⟩⟩

theorem standard_loop_none_run (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) (hout : standardLoop S base O fuel st = none) :
    ∃ states, RealStandardRun (positiveDomain S) (realC S) (realH S)
      (-realValue st.parameter) states ∧ states.length=fuel := by
  induction fuel generalizing st with
  | zero => exact ⟨[],.nil _,rfl⟩
  | succ fuel ih =>
    cases he : standardStep S base O st with
    | stop answer => simp [standardLoop,he] at hout
    | advance next =>
      have ht : standardLoop S base O fuel next=none := by
        simpa only [standardLoop,he] using hout
      obtain ⟨states,hr,hl⟩ := ih next ht
      have hp := standard_step_parameter S base O st next he
      rw [hp,standard_negative_value] at hr
      exact ⟨(-realValue st.parameter,st.witness)::states,
        .cons (state_real_nonterminal S base st) hr,by simp [hl]⟩

theorem accelerated_loop_none_run (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) (hout : acceleratedLoop S base O fuel st = none) :
    ∃ states, DKNVReal.AdvanceRun (positiveDomain S) (realC S) (realH S)
      (-realValue st.parameter) st.witness states ∧ states.length=fuel := by
  induction fuel generalizing st with
  | zero => exact ⟨[],.nil _ _,rfl⟩
  | succ fuel ih =>
    cases he : acceleratedStep S base O st with
    | stop answer => simp [acceleratedLoop,he] at hout
    | advance next =>
      have ht : acceleratedLoop S base O fuel next=none := by
        simpa only [acceleratedLoop,he] using hout
      obtain ⟨states,hr,hl⟩ := ih next ht
      exact ⟨(-realValue st.parameter,st.witness)::states,
        .cons (state_real_nonterminal S base st)
          (accelerated_step_continues S base O st next he) hr,by simp [hl]⟩

theorem standard_loop_terminates (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (M : Nat) (cs hs : List ℝ) (bits : α → List Bool)
    (hcs : cs.length=M) (hhs : hs.length=M) (hbits : ∀ x,(bits x).length=M)
    (hc : ∀ x,realBinaryDot cs (bits x)=realC S x)
    (hh : ∀ x,realBinaryDot hs (bits x)=realH S x) (st : State S base) :
    ∃ answer, standardLoop S base O (realIterationBound M) st=some answer := by
  have hne := state_positive_domain_nonempty S base st
  have hM := DKNVReal.positive_denominator_dimension (positiveDomain S) (realH S) hne
    (positive_denominators S) M hs bits hhs hh
  cases hout : standardLoop S base O (realIterationBound M) st with
  | some answer => exact ⟨answer,rfl⟩
  | none =>
    obtain ⟨states,hr,hl⟩ := standard_loop_none_run S base O _ st hout
    have hb := real_standard_run_dimension_bound (positiveDomain S) (realC S) (realH S)
      (positive_denominators S) M hM cs hs bits hcs hhs hbits hc hh _ states hr
    omega

theorem accelerated_loop_terminates (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (M : Nat) (cs hs : List ℝ) (bits : α → List Bool)
    (hcs : cs.length=M) (hhs : hs.length=M) (hbits : ∀ x,(bits x).length=M)
    (hc : ∀ x,realBinaryDot cs (bits x)=realC S x)
    (hh : ∀ x,realBinaryDot hs (bits x)=realH S x) (st : State S base) :
    ∃ answer, acceleratedLoop S base O (DKNVReal.acceleratedFuel M) st=some answer := by
  have hne := state_positive_domain_nonempty S base st
  have hM := DKNVReal.positive_denominator_dimension (positiveDomain S) (realH S) hne
    (positive_denominators S) M hs bits hhs hh
  cases hout : acceleratedLoop S base O (DKNVReal.acceleratedFuel M) st with
  | some answer => exact ⟨answer,rfl⟩
  | none =>
    obtain ⟨states,hr,hl⟩ := accelerated_loop_none_run S base O _ st hout
    have hb := DKNVReal.run_dimension_bound (positiveDomain S) (realC S) (realH S) hne
      (positive_denominators S) M hM cs hs bits hcs hhs hbits hc hh _ _ states hr
    unfold DKNVReal.acceleratedFuel at hl
    omega

end Paper2Math.BlossomNewton
