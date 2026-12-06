import Paper2.FractionalIteration

/-! Finite termination from strict denominator descent. The fuel bound here is
the finite-domain cardinality, not the support-dimensional accelerated bound. -/
namespace Paper2
namespace Fractional

private theorem filter_length_mono (D : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ D, p x = true → q x = true) :
    (D.filter p).length ≤ (D.filter q).length := by
  induction D with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
    have hh := hpq x List.mem_cons_self
    cases hx : p x <;> cases hq : q x <;> simp_all <;> omega

private theorem filter_length_strict (D : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ D, p x = true → q x = true)
    (x : α) (hx : x ∈ D) (hp : p x = false) (hq : q x = true) :
    (D.filter p).length < (D.filter q).length := by
  induction D with
  | nil => simp at hx
  | cons y ys ih =>
    have htail : ∀ z ∈ ys, p z = true → q z = true :=
      fun z hz => hpq z (List.mem_cons_of_mem y hz)
    rcases List.mem_cons.mp hx with he | ht
    · subst y
      have hm := filter_length_mono ys p q htail
      simp [hp,hq]
      omega
    · have hi := ih htail ht
      have hh := hpq y List.mem_cons_self
      cases hy : p y <;> cases hqy : q y <;> simp_all <;> omega

def denominatorRank (D : List α) (h : α → Rat) (x : α) : Nat :=
  (D.filter (fun y => decide (h y < h x))).length

theorem denominator_rank_lt (D : List α) (h : α → Rat) (x y : α)
    (hy : y ∈ D) (hxy : h y < h x) : denominatorRank D h y < denominatorRank D h x := by
  unfold denominatorRank
  refine filter_length_strict D _ _ ?_ y hy ?_ ?_
  · intro z _ hz
    simp only [decide_eq_true_eq] at *
    grind
  · simp
  · simp [hxy]

theorem denominator_rank_le (D : List α) (h : α → Rat) (x : α) :
    denominatorRank D h x ≤ D.length := List.length_filter_le _ _

def lookAheadLoop (c h : α → Rat) (solve : Rat → α) : Nat → Rat → α → Option (Rat × α)
  | 0, _, _ => none
  | fuel+1, δ, x =>
    if residual c h δ x = 0 then some (δ,x) else
    match lookAheadStep c h solve δ x with
    | .stop μ y => some (μ,y)
    | .advance μ y => lookAheadLoop c h solve fuel μ y

/-- An actual loop with finite fuel returns an exact attained ratio minimum.
No external iteration theorem is needed for this correctness result. -/
theorem look_ahead_loop_terminates (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (solve : Rat → α)
    (hs : ExactResidualSolver D c h solve) (fuel : Nat) (δ : Rat) (x : α)
    (hx : Minimizes D c h δ x) (hn : residual c h δ x ≤ 0)
    (hrank : denominatorRank D h x < fuel) :
    ∃ p, lookAheadLoop c h solve fuel δ x = some p ∧ OptimalRatio D c h p.1 p.2 := by
  induction fuel generalizing δ x with
  | zero => omega
  | succ fuel ih =>
    by_cases hz : residual c h δ x = 0
    · refine ⟨(δ,x),?_,(zero_residual_iff_optimal D c h hp δ x hx).mp hz⟩
      simp [lookAheadLoop,hz]
    · have hnt : Nonterminal D c h δ x := ⟨hx,by grind⟩
      have hc := look_ahead_step_correct D c h hp solve hs δ x hnt
      cases he : lookAheadStep c h solve δ x with
      | stop μ y =>
        simp only [he] at hc
        exact ⟨(μ,y),by simp [lookAheadLoop,hz,he],hc⟩
      | advance μ y =>
        simp only [he] at hc
        have hr := denominator_rank_lt D h x y hc.1.1.1 hc.2.2.1
        obtain ⟨p,hp',ho⟩ := ih μ y hc.1.1 (Rat.le_of_lt hc.1.2) (by omega)
        exact ⟨p,by simpa [lookAheadLoop,hz,he] using hp',ho⟩

def finiteLookAheadSolver (D : List α) (c h : α → Rat) (solve : Rat → α) : Option (Rat × α) :=
  let x₀ := solve 0
  let δ₀ := ratio c h x₀
  lookAheadLoop c h solve (D.length+1) δ₀ (solve δ₀)

theorem finite_look_ahead_solver_correct (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (solve : Rat → α)
    (hs : ExactResidualSolver D c h solve) :
    ∃ p, finiteLookAheadSolver D c h solve = some p ∧ OptimalRatio D c h p.1 p.2 := by
  apply look_ahead_loop_terminates D c h hp solve hs
  · exact hs _
  · exact feasible_ratio_initializes D c h hp (solve 0) _ (hs 0).1 (hs _)
  · have hb := denominator_rank_le D h (solve (ratio c h (solve 0)))
    omega

end Fractional
end Paper2
