import Paper2.FractionalTermination

/-! The standard Newton--Dinkelbach loop on a finite fixed domain.  Its
finite-termination argument counts candidate ratios and assumes no complexity
bound. Every residual optimizer can break ties arbitrarily. -/
namespace Paper2
namespace Fractional

abbrev StandardState (α : Type) := Rat × α

/-- Source states of a standard run. The last recorded optimizer may already
have optimal ratio; its negative current residual still causes one final update. -/
inductive StandardRun (D : List α) (c h : α → Rat) :
    Rat → List (StandardState α) → Prop
  | nil (δ) : StandardRun D c h δ []
  | cons {δ x states} (nonterminal : Nonterminal D c h δ x)
      (tail : StandardRun D c h (ratio c h x) states) :
      StandardRun D c h δ ((δ,x) :: states)

def candidateRank (D : List α) (c h : α → Rat) (δ : Rat) : Nat :=
  (D.filter (fun x => decide (ratio c h x < δ))).length

private theorem filter_length_monotone (D : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ D, p x = true → q x = true) :
    (D.filter p).length ≤ (D.filter q).length := by
  induction D with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
    have hh := hpq x List.mem_cons_self
    cases hx : p x <;> cases hq : q x <;> simp_all <;> omega

private theorem filter_length_strictly_monotone (D : List α) (p q : α → Bool)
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
      have hm := filter_length_monotone ys p q htail
      simp [hp,hq]
      omega
    · have hi := ih htail ht
      have hh := hpq y List.mem_cons_self
      cases hy : p y <;> cases hqy : q y <;> simp_all <;> omega

theorem candidate_rank_le (D : List α) (c h : α → Rat) (δ : Rat) :
    candidateRank D c h δ ≤ D.length := List.length_filter_le _ _

theorem candidate_rank_decreases (D : List α) (c h : α → Rat)
    (δ : Rat) (x : α) (hx : x ∈ D) (hδ : ratio c h x < δ) :
    candidateRank D c h (ratio c h x) < candidateRank D c h δ := by
  unfold candidateRank
  refine filter_length_strictly_monotone D _ _ ?_ x hx ?_ ?_
  · intro y _ hy
    simp only [decide_eq_true_eq] at *
    grind
  · simp
  · simp [hδ]

theorem shifted_ratio_initializes (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (x y : α) (hx : x ∈ D)
    (hy : Minimizes D c h (ratio c h x+1) y) :
    residual c h (ratio c h x+1) y < 0 := by
  have hh := hp x hx
  have hm := ratio_mul c h x hh
  have he := hy.2 x hx
  unfold residual at he ⊢
  grind

/-- Each iteration performs exactly one residual query at its current parameter. -/
def standardLoop (c h : α → Rat) (solve : Rat → α) : Nat → Rat → Option (Rat × α)
  | 0, _ => none
  | fuel+1, δ =>
    let x := solve δ
    if residual c h δ x = 0 then some (δ,x)
    else standardLoop c h solve fuel (ratio c h x)

theorem standard_loop_some_correct (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (solve : Rat → α)
    (hs : ExactResidualSolver D c h solve) (fuel : Nat) (δ : Rat)
    (out : Rat × α) (hout : standardLoop c h solve fuel δ = some out) :
    OptimalRatio D c h out.1 out.2 := by
  induction fuel generalizing δ out with
  | zero => simp [standardLoop] at hout
  | succ fuel ih =>
    by_cases hz : residual c h δ (solve δ) = 0
    · have he : (δ,solve δ) = out := by
        simpa only [standardLoop,hz,ite_true,Option.some.injEq] using hout
      subst out
      exact (zero_residual_iff_optimal D c h hp _ _ (hs _)).mp hz
    · apply ih (ratio c h (solve δ)) out
      simpa only [standardLoop,hz,ite_false] using hout

theorem standard_loop_terminates (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (solve : Rat → α)
    (hs : ExactResidualSolver D c h solve) (fuel : Nat) (δ : Rat)
    (hn : residual c h δ (solve δ) ≤ 0)
    (hrank : candidateRank D c h δ < fuel) :
    ∃ out, standardLoop c h solve fuel δ = some out ∧ OptimalRatio D c h out.1 out.2 := by
  induction fuel generalizing δ with
  | zero => omega
  | succ fuel ih =>
    by_cases hz : residual c h δ (solve δ) = 0
    · exact ⟨(δ,solve δ),by simp [standardLoop,hz],
        (zero_residual_iff_optimal D c h hp _ _ (hs _)).mp hz⟩
    · have hnt : Nonterminal D c h δ (solve δ) := ⟨hs _,by grind⟩
      have hd := standard_point_decreases D c h hp δ _ hnt
      have hr := candidate_rank_decreases D c h δ _ (hs _).1 hd
      have hn' := feasible_ratio_initializes D c h hp (solve δ) _ (hs _).1 (hs _)
      obtain ⟨out,ho,hopt⟩ := ih _ hn' (by omega)
      exact ⟨out,by simpa only [standardLoop,hz,ite_false] using ho,hopt⟩

def finiteStandardSolver (D : List α) (c h : α → Rat) (solve : Rat → α) : Option (Rat × α) :=
  let x₀ := solve 0
  standardLoop c h solve (D.length+1) (ratio c h x₀+1)

theorem finite_standard_solver_correct (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (solve : Rat → α)
    (hs : ExactResidualSolver D c h solve) :
    ∃ out, finiteStandardSolver D c h solve = some out ∧ OptimalRatio D c h out.1 out.2 := by
  apply standard_loop_terminates D c h hp solve hs
  · exact Rat.le_of_lt (shifted_ratio_initializes D c h hp (solve 0) _ (hs 0).1 (hs _))
  · have hb := candidate_rank_le D c h (ratio c h (solve 0)+1)
    omega

/-- If finite fuel runs out, every queried source state was nonterminal and
obeyed the exact standard update. This statement supports an independent
support-dimensional bound on actual executions. -/
theorem standard_loop_none_produces_run (D : List α) (c h : α → Rat)
    (hp : PositiveDenominators D h) (solve : Rat → α)
    (hs : ExactResidualSolver D c h solve) (fuel : Nat) (δ : Rat)
    (hn : residual c h δ (solve δ) ≤ 0)
    (hout : standardLoop c h solve fuel δ = none) :
    ∃ states, StandardRun D c h δ states ∧ states.length = fuel := by
  induction fuel generalizing δ with
  | zero => exact ⟨[],.nil _,rfl⟩
  | succ fuel ih =>
    by_cases hz : residual c h δ (solve δ) = 0
    · simp [standardLoop,hz] at hout
    · have hnt : Nonterminal D c h δ (solve δ) := ⟨hs _,by grind⟩
      have hn' := feasible_ratio_initializes D c h hp (solve δ) _ (hs _).1 (hs _)
      have he : standardLoop c h solve fuel (ratio c h (solve δ)) = none := by
        simpa only [standardLoop,hz,ite_false] using hout
      obtain ⟨states,hr,hl⟩ := ih _ hn' he
      exact ⟨(δ,solve δ)::states,.cons hnt hr,by simp [hl]⟩

end Fractional
end Paper2
