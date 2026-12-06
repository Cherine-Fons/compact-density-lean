import Paper2Math.BlossomNewtonQueries
import Paper2.ParameterBitBounds

/-! Unreduced parameter bounds for the same concrete blossom adapter, including
rejected reflected queries. Standard resets do not accumulate prior length. -/
noncomputable section
namespace Paper2Math.BlossomNewton
open Paper2
open Paper2Math.WYZReal

variable {α : Type*}

def DataBound (S : Family α) (Q : Nat) : Prop :=
  ∀ x ∈ positiveDomain S, S.A x ≤ 2*(Q : Int) ∧ S.B x ≤ 3*(Q : Int)-1

theorem standard_parameter_height (S : Family α) (Q : Nat) (hb : DataBound S Q)
    (x : α) (hx : x ∈ positiveDomain S) :
    parameterHeight (standardParameter S x ((mem_positive_domain S x).mp hx).2) ≤ 3*Q+3 := by
  have hdata := hb x hx
  have hA := S.numerator_nonnegative x ((mem_positive_domain S x).mp hx).1
  have hB := ((mem_positive_domain S x).mp hx).2
  change max ((S.A x).natAbs+1) ((S.B x).toNat+1) ≤ 3*Q+3
  omega

theorem reflected_height (S : Family α) (Q : Nat) (hb : DataBound S Q)
    (x : α) (hx : x ∈ positiveDomain S) (p : StoredParameter) :
    parameterHeight (reflectedParameter p
      (standardParameter S x ((mem_positive_domain S x).mp hx).2)) ≤
        (9*Q+9)*parameterHeight p := by
  have hr := reflected_parameter_height p (standardParameter S x ((mem_positive_domain S x).mp hx).2)
  have hs := standard_parameter_height S Q hb x hx
  have hm := Nat.mul_le_mul_right (parameterHeight p) (Nat.mul_le_mul_left 3 hs)
  nlinarith

inductive ParameterRun (S : Family α) (base : StoredParameter) : Nat → StoredParameter → Prop
  | initial : ParameterRun S base 0 base
  | reset {k p} (previous : ParameterRun S base k p) (x : α)
      (hx : x ∈ positiveDomain S) :
      ParameterRun S base (k+1) (standardParameter S x ((mem_positive_domain S x).mp hx).2)
  | reflect {k p} (previous : ParameterRun S base k p) (x : α)
      (hx : x ∈ positiveDomain S) :
      ParameterRun S base (k+1)
        (reflectedParameter p (standardParameter S x ((mem_positive_domain S x).mp hx).2))

theorem parameter_run_height (S : Family α) (base : StoredParameter) (Q : Nat)
    (hb : DataBound S Q) (hbase : parameterHeight base ≤ Q+1)
    (k : Nat) (p : StoredParameter) (hr : ParameterRun S base k p) :
    parameterHeight p ≤ 2^((k+1)*parameterBitIncrement Q) := by
  have hm := parameter_multiplier_le_power Q
  induction hr with
  | initial => simp only [Nat.zero_add,Nat.one_mul]; omega
  | @reset k p _ x hx ih =>
    have hs := standard_parameter_height S Q hb x hx
    have he : 2^parameterBitIncrement Q ≤ 2^((k+1+1)*parameterBitIncrement Q) :=
      Nat.pow_le_pow_right (by decide) (by
        have h := Nat.mul_le_mul_right (parameterBitIncrement Q) (show 1≤k+1+1 by omega)
        simpa only [Nat.one_mul] using h)
    omega
  | @reflect k p _ x hx ih =>
    have hs := reflected_height S Q hb x hx p
    have hprod := Nat.mul_le_mul hm ih
    have he : 2^parameterBitIncrement Q*2^((k+1)*parameterBitIncrement Q) =
        2^((k+1+1)*parameterBitIncrement Q) := by
      rw [← Nat.pow_add]
      congr 1
      ring
    rw [he] at hprod
    exact le_trans hs hprod

theorem parameter_run_bits (S : Family α) (base : StoredParameter) (Q : Nat)
    (hb : DataBound S Q) (hbase : parameterHeight base ≤ Q+1)
    (k : Nat) (p : StoredParameter) (hr : ParameterRun S base k p) :
    signedBitLength p.numerator ≤ (k+1)*parameterBitIncrement Q+2 ∧
      magnitudeBitLength (p.denominator : Int) ≤ (k+1)*parameterBitIncrement Q+1 :=
  integer_bits_of_height_bound p _ (parameter_run_height S base Q hb hbase k p hr)

theorem state_standard_run (S : Family α) (base : StoredParameter) (st : State S base)
    (k : Nat) (hr : ParameterRun S base k st.parameter) :
    ParameterRun S base (k+1) (standardOf S base st) :=
  .reset hr st.witness ((mem_positive_domain S st.witness).mpr
    ⟨st.minimizes.1,state_positive S base st⟩)

theorem state_reflection_run (S : Family α) (base : StoredParameter) (st : State S base)
    (k : Nat) (hr : ParameterRun S base k st.parameter) :
    ParameterRun S base (k+1) (reflectionOf S base st) :=
  .reflect hr st.witness ((mem_positive_domain S st.witness).mpr
    ⟨st.minimizes.1,state_positive S base st⟩)

theorem advanced_parameter_run (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st next : State S base) (k : Nat) (hr : ParameterRun S base k st.parameter)
    (he : acceleratedStep S base O st=.advance next) :
    ParameterRun S base (k+1) next.parameter := by
  rcases accelerated_step_parameter S base O st next he with hp | hp
  · rw [hp]
    exact state_standard_run S base st k hr
  · rw [hp]
    exact state_reflection_run S base st k hr

theorem accelerated_step_query_run (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) (k : Nat) (hr : ParameterRun S base k st.parameter)
    (p : StoredParameter) (hp : p ∈ acceleratedStepQueries S base O st) :
    ParameterRun S base (k+1) p := by
  rcases accelerated_step_query_shape S base O st p hp with rfl | rfl
  · exact state_standard_run S base st k hr
  · exact state_reflection_run S base st k hr

theorem accelerated_loop_query_run (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) (k : Nat) (hr : ParameterRun S base k st.parameter)
    (p : StoredParameter) (hp : p ∈ acceleratedLoopQueries S base O fuel st) :
    ∃ j, j≤k+fuel ∧ ParameterRun S base j p := by
  induction fuel generalizing st k with
  | zero => simp [acceleratedLoopQueries] at hp
  | succ fuel ih =>
    simp only [acceleratedLoopQueries,List.mem_append] at hp
    rcases hp with hp | hp
    · exact ⟨k+1,by omega,accelerated_step_query_run S base O st k hr p hp⟩
    · cases he : acceleratedStep S base O st with
      | stop answer => simp only [he,List.not_mem_nil] at hp
      | advance next =>
        rw [he] at hp
        obtain ⟨j,hj,hjr⟩ := ih next (k+1) (advanced_parameter_run S base O st next k hr he) hp
        exact ⟨j,by omega,hjr⟩

theorem initial_state_parameter (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) (he : initialQuery S base O=.iterate st) : st.parameter=base := by
  unfold initialQuery at he
  split at he
  · cases he
  · dsimp only at he
    split at he
    · cases he
      rfl
    · cases he

theorem accelerated_query_run (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (p : StoredParameter) (hp : p ∈ acceleratedQueriesWithFuel S base O fuel) :
    ∃ k, k≤fuel ∧ ParameterRun S base k p := by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨0,by omega,.initial⟩
  · cases he : initialQuery S base O with
    | degree bound => simp only [he,List.not_mem_nil] at hp
    | iterate st =>
      rw [he] at hp
      have hr : ParameterRun S base 0 st.parameter := by
        rw [initial_state_parameter S base O st he]
        exact .initial
      obtain ⟨k,hk,hkr⟩ := accelerated_loop_query_run S base O fuel st 0 hr p hp
      exact ⟨k,by omega,hkr⟩

/-- Every queried stored pair, accepted or rejected, obeys the additive
logarithmic recurrence along this concrete adapter's own query trace. -/
theorem accelerated_query_bits (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (Q : Nat) (hb : DataBound S Q) (hbase : parameterHeight base ≤ Q+1)
    (fuel : Nat) (p : StoredParameter) (hp : p ∈ acceleratedQueriesWithFuel S base O fuel) :
    signedBitLength p.numerator ≤ (fuel+1)*parameterBitIncrement Q+2 ∧
      magnitudeBitLength (p.denominator : Int) ≤ (fuel+1)*parameterBitIncrement Q+1 := by
  obtain ⟨k,hk,hr⟩ := accelerated_query_run S base O fuel p hp
  have hb := parameter_run_bits S base Q hb hbase k p hr
  have hm := Nat.mul_le_mul_right (parameterBitIncrement Q) (Nat.add_le_add_right hk 1)
  omega

theorem standard_loop_query_shape (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) (p : StoredParameter)
    (hp : p ∈ standardLoopQueries S base O fuel st) :
    ∃ x, ∃ hx : x ∈ positiveDomain S,
      p=standardParameter S x ((mem_positive_domain S x).mp hx).2 := by
  induction fuel generalizing st with
  | zero => simp [standardLoopQueries] at hp
  | succ fuel ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨st.witness,(mem_positive_domain S st.witness).mpr
        ⟨st.minimizes.1,state_positive S base st⟩,rfl⟩
    · cases he : standardStep S base O st with
      | stop answer => simp only [he,List.not_mem_nil] at hp
      | advance next =>
        rw [he] at hp
        exact ih next hp

theorem standard_query_bits (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (Q : Nat) (hb : DataBound S Q) (hbase : parameterHeight base ≤ Q+1)
    (fuel : Nat) (p : StoredParameter) (hp : p ∈ standardQueriesWithFuel S base O fuel) :
    signedBitLength p.numerator ≤ parameterBitIncrement Q+2 ∧
      magnitudeBitLength (p.denominator : Int) ≤ parameterBitIncrement Q+1 := by
  apply integer_bits_of_height_bound
  have hm := parameter_multiplier_le_power Q
  rcases List.mem_cons.mp hp with rfl | hp
  · omega
  · cases he : initialQuery S base O with
    | degree bound => simp only [he,List.not_mem_nil] at hp
    | iterate st =>
      rw [he] at hp
      obtain ⟨x,hx,rfl⟩ := standard_loop_query_shape S base O fuel st p hp
      have hs := standard_parameter_height S Q hb x hx
      omega

theorem accelerated_query_bits_rate (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (Q : Nat) (hb : DataBound S Q) (hbase : parameterHeight base ≤ Q+1)
    (M : Nat) (hM : 0<M) (p : StoredParameter)
    (hp : p ∈ acceleratedQueriesWithFuel S base O (DKNVReal.acceleratedFuel M)) :
    signedBitLength p.numerator ≤ 50*M*(M.log2+1)*((Q+1).log2+5)+2 ∧
      magnitudeBitLength (p.denominator : Int) ≤ 50*M*(M.log2+1)*((Q+1).log2+5)+1 := by
  have hbits := accelerated_query_bits S base O Q hb hbase _ p hp
  have hrate := DKNVReal.accelerated_iteration_bound_rate M hM
  have hm := Nat.mul_le_mul_right (parameterBitIncrement Q) hrate
  unfold DKNVReal.acceleratedIterationBound parameterBitIncrement at *
  omega

end Paper2Math.BlossomNewton
