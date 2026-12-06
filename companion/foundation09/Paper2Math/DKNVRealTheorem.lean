import Paper2Math.DKNVRealLoop
import Paper2.MainOperationBound

/-! The full real fixed-binary-domain accelerated Newton theorem, including
an arbitrary initial negative supergradient. No root or iteration-rate
assumption is supplied by the caller. -/
noncomputable section
namespace Paper2Math.DKNVReal
open Paper2Math.WYZReal
open Paper2.DKNV

variable {α : Type*}

def residualCoefficients (cs hs : List ℝ) (ρ : ℝ) : List ℝ :=
  List.zipWith (fun c h => c-ρ*h) cs hs

theorem residual_coefficients_length (cs hs : List ℝ) (ρ : ℝ)
    (hlen : cs.length = hs.length) : (residualCoefficients cs hs ρ).length = cs.length := by
  simp [residualCoefficients,hlen]

theorem binary_residual_identity (cs hs : List ℝ) (ρ : ℝ) (bits : List Bool)
    (hlen : cs.length = hs.length) :
    realBinaryDot (residualCoefficients cs hs ρ) bits =
      realBinaryDot cs bits-ρ*realBinaryDot hs bits := by
  induction cs generalizing hs bits with
  | nil =>
    have he : hs=[] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hs
    simp [residualCoefficients,realBinaryDot]
  | cons c cs ih =>
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      have ht : cs.length=hs.length := by simpa using hlen
      cases bits with
      | nil => simp [realBinaryDot]
      | cons b bs =>
        have hb := ih hs bs ht
        cases b <;> simp only [residualCoefficients,List.zipWith_cons_cons,
          realBinaryDot,Bool.false_eq_true,ite_false,ite_true,zero_add] at * <;> linarith

theorem run_dimension_bound (D : List α) (c h : α → ℝ) (hne : D ≠ [])
    (hp : RealPositiveDenominators D h) (M : Nat) (hM : 0 < M)
    (cs hs : List ℝ) (bits : α → List Bool)
    (hcs : cs.length=M) (hhs : hs.length=M) (hbits : ∀ x,(bits x).length=M)
    (hc : ∀ x,realBinaryDot cs (bits x)=c x)
    (hh : ∀ x,realBinaryDot hs (bits x)=h x)
    (δ : ℝ) (x : α) (states : List (State α))
    (hrun : AdvanceRun D c h δ x states) :
    states.length ≤ 2*twoStepDimensionBound M := by
  obtain ⟨ρ,hroot⟩ := root_exists D c h hne hp
  let ws := residualCoefficients cs hs ρ
  let weights := ws.map abs
  let rows := states.map (fun s => realSignAdjustedVector ws (bits s.2))
  have hwlen : ws.length=M := (residual_coefficients_length cs hs ρ (hcs.trans hhs.symm)).trans hcs
  have hid (s : State α) :
      realTernaryDot weights (realSignAdjustedVector ws (bits s.2)) = potential c h ρ s.2 := by
    rw [show weights=ws.map abs from rfl,real_sign_adjusted_dot]
    rw [show ws=residualCoefficients cs hs ρ from rfl,
      binary_residual_identity cs hs ρ (bits s.2) (hcs.trans hhs.symm),hc,hh]
    rfl
  have hvalues : rows.map (realTernaryDot weights)=states.map (fun s => potential c h ρ s.2) := by
    simp only [rows,List.map_map]
    apply List.map_congr_left
    intro s _
    exact hid s
  have hpositive : ∀ row ∈ rows, 0 < realTernaryDot weights row := by
    intro row hrow
    have hm : realTernaryDot weights row ∈ rows.map (realTernaryDot weights) :=
      List.mem_map.mpr ⟨row,hrow,rfl⟩
    rw [hvalues] at hm
    exact run_potentials_positive D c h hp ρ hroot δ x states hrun _ hm
  have hchain : RealTwoStepChain (rows.map (realTernaryDot weights)) := by
    rw [hvalues]
    exact run_potential_chain D c h hp ρ hroot δ x states hrun
  have hbound := real_two_step_sequence_length_bound M hM weights rows
    (by simp only [weights,List.length_map,hwlen])
    (by
      intro w hw
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
      exact abs_nonneg v)
    (by
      intro row hr
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
      exact (real_sign_adjusted_length ws (bits s.2) (hwlen.trans (hbits s.2).symm)).trans (hbits s.2))
    (by
      intro row hr
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
      intro z hz
      rcases real_sign_adjusted_ternary ws (bits s.2) z hz with rfl | rfl | rfl <;> decide)
    hpositive hchain
  simpa only [rows,List.length_map] using hbound

def acceleratedFuel (M : Nat) : Nat := 2*twoStepDimensionBound M+1

def acceleratedIterationBound (M : Nat) : Nat := acceleratedFuel M+1

theorem accelerated_loop_terminates (D : List α) (c h : α → ℝ) (hne : D ≠ [])
    (hp : RealPositiveDenominators D h) (M : Nat) (hM : 0 < M)
    (cs hs : List ℝ) (bits : α → List Bool)
    (hcs : cs.length=M) (hhs : hs.length=M) (hbits : ∀ x,(bits x).length=M)
    (hc : ∀ x,realBinaryDot cs (bits x)=c x)
    (hh : ∀ x,realBinaryDot hs (bits x)=h x)
    (solve : ℝ → α) (hsolve : ExactResidualSolver D c h solve)
    (δ : ℝ) (x : α) (hx : RealMinimizes D c h δ x)
    (hn : realResidual c h δ x ≤ 0) :
    ∃ out, acceleratedLoop c h solve (acceleratedFuel M) δ x = some out ∧
      OptimalRatio D c h out.1 out.2 := by
  cases hout : acceleratedLoop c h solve (acceleratedFuel M) δ x with
  | none =>
    obtain ⟨states,hr,hl⟩ := accelerated_loop_none_produces_run D c h hp solve hsolve
      _ δ x hx hn hout
    have hb := run_dimension_bound D c h hne hp M hM cs hs bits hcs hhs hbits hc hh δ x states hr
    unfold acceleratedFuel at hl
    omega
  | some out =>
    exact ⟨out,rfl,accelerated_loop_some_correct D c h hp solve hsolve _ δ x hx hn out hout⟩

/-- A nonempty fixed binary domain with a positive linear denominator cannot
have zero dimension. This derives, rather than assumes, the dimensional guard. -/
theorem positive_denominator_dimension (D : List α) (h : α → ℝ) (hne : D ≠ [])
    (hp : RealPositiveDenominators D h) (M : Nat) (hs : List ℝ)
    (bits : α → List Bool) (hhs : hs.length=M)
    (hh : ∀ x,realBinaryDot hs (bits x)=h x) : 0 < M := by
  by_contra hnot
  have hzero : M=0 := by omega
  have hempty : hs=[] := List.eq_nil_of_length_eq_zero (hhs.trans hzero)
  obtain ⟨x,hx,_⟩ := finite_minimizer_exists D h hne
  have he := hh x
  have hp' := hp x hx
  simp only [hempty,realBinaryDot] at he
  linarith

/-- Full printed P2-029: arbitrary real coefficients, any exact residual
minimizers, F(delta0)<=0, and any negative GLOBAL supergradient at delta0.
Neither a root nor a dimension bound nor an active initial slope is assumed. -/
theorem accelerated_newton_real_theorem (D : List α) (c h : α → ℝ)
    (hne : D ≠ []) (hp : RealPositiveDenominators D h)
    (M : Nat) (cs hs : List ℝ) (bits : α → List Bool)
    (hcs : cs.length=M) (hhs : hs.length=M) (hbits : ∀ x,(bits x).length=M)
    (hc : ∀ x,realBinaryDot cs (bits x)=c x)
    (hh : ∀ x,realBinaryDot hs (bits x)=h x)
    (solve : ℝ → α) (hsolve : ExactResidualSolver D c h solve)
    (δ₀ r₀ g₀ : ℝ) (hvalue : r₀=residualValue c h solve δ₀)
    (hnegative : r₀≤0) (hslope : g₀<0)
    (hsuper : Supergradient (residualValue c h solve) δ₀ g₀) :
    ∃ out, acceleratedFromSupergradient c h solve (acceleratedFuel M) δ₀ r₀ g₀ = some out ∧
      OptimalRatio D c h out.1 out.2 := by
  have hM := positive_denominator_dimension D h hne hp M hs bits hhs hh
  by_cases hz : r₀=0
  · refine ⟨(δ₀,solve δ₀),by simp only [acceleratedFromSupergradient,hz,ite_true],?_⟩
    apply zero_minimum_optimal D c h hp δ₀ (solve δ₀) (hsolve δ₀)
    change residualValue c h solve δ₀ = 0
    rw [← hvalue,hz]
  · have hn : r₀<0 := lt_of_le_of_ne hnegative hz
    obtain ⟨ρ,hr⟩ := root_exists D c h hne hp
    have hb := supergradient_newton_bounds D c h solve hsolve ρ δ₀ r₀ g₀ hr hvalue hn hslope hsuper
    have hnv := above_root_nonpositive_minimum hp hr (hsolve (δ₀-r₀/g₀)) hb.1
    have hstep := look_ahead_at_correct D c h hp solve hsolve δ₀ (δ₀-r₀/g₀) hb.2 hnv
    cases he : lookAheadAt c h solve δ₀ (δ₀-r₀/g₀) with
    | stop μ y =>
      rw [he] at hstep
      exact ⟨(μ,y),by simp only [acceleratedFromSupergradient,hz,ite_false,he],hstep⟩
    | advance μ y =>
      rw [he] at hstep
      obtain ⟨out,hout,hopt⟩ := accelerated_loop_terminates D c h hne hp M hM
        cs hs bits hcs hhs hbits hc hh solve hsolve μ y hstep.1.1 (le_of_lt hstep.1.2)
      refine ⟨out,?_,hopt⟩
      simpa only [acceleratedFromSupergradient,hz,ite_false,he] using hout

/-- The explicit iteration budget is O(M log M); +1 handles M=1 uniformly. -/
theorem accelerated_iteration_bound_rate (M : Nat) (hM : 0 < M) :
    acceleratedIterationBound M ≤ 50*M*(M.log2+1) := by
  by_cases hone : M=1
  · subst M
    decide
  · have hm : 2≤M := by omega
    have hb := Paper2.DensityRAM.support_logarithmic_factor_bound M hm
    unfold acceleratedIterationBound acceleratedFuel twoStepDimensionBound geometricDimensionBound
    nlinarith

end Paper2Math.DKNVReal
