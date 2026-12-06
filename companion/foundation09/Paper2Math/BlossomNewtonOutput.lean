import Paper2Math.BlossomNewtonBits

/-! Feasibility of every literal query and connection of returned stored
parameters to the same query trace whose count and lengths are bounded. -/
noncomputable section
namespace Paper2Math.BlossomNewton
open Paper2

variable {α : Type*}

def IndexAnswer.parameter (S : Family α) (base : StoredParameter) : IndexAnswer S base → StoredParameter
  | .degree _ => base
  | .density answer => answer.parameter

theorem answer_parameter_value (S : Family α) (base : StoredParameter)
    (answer : IndexAnswer S base) :
    realValue (answer.parameter S base) = answer.value S base := by
  cases answer <;> rfl

theorem standard_step_stop_parameter (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) (answer : Answer S base)
    (he : standardStep S base O st = .stop answer) : answer.parameter = standardOf S base st := by
  dsimp only [standardStep] at he
  split at he
  · cases he; rfl
  · cases he

theorem accelerated_step_stop_parameter (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) (answer : Answer S base)
    (he : acceleratedStep S base O st = .stop answer) : answer.parameter = standardOf S base st := by
  dsimp only [acceleratedStep] at he
  split at he
  · cases he; rfl
  · split at he <;> cases he

theorem standard_query_in_accelerated_step (S : Family α) (base : StoredParameter)
    (O : Oracle S base) (st : State S base) :
    standardOf S base st ∈ acceleratedStepQueries S base O st := by
  dsimp only [acceleratedStepQueries]
  split <;> simp only [List.mem_cons,true_or]

theorem standard_loop_output_queried (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) (answer : Answer S base)
    (hout : standardLoop S base O fuel st = some answer) :
    answer.parameter ∈ standardLoopQueries S base O fuel st := by
  induction fuel generalizing st with
  | zero => simp [standardLoop] at hout
  | succ fuel ih =>
    cases he : standardStep S base O st with
    | stop a =>
      have ha : a=answer := by simpa only [standardLoop,he,Option.some.injEq] using hout
      subst a
      rw [standard_step_stop_parameter S base O st answer he]
      exact List.mem_cons_self
    | advance next =>
      have hh : standardLoop S base O fuel next=some answer := by
        simpa only [standardLoop,he] using hout
      have hm := ih next hh
      simpa only [standardLoopQueries,he,List.mem_cons] using Or.inr hm

theorem accelerated_loop_output_queried (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) (answer : Answer S base)
    (hout : acceleratedLoop S base O fuel st = some answer) :
    answer.parameter ∈ acceleratedLoopQueries S base O fuel st := by
  induction fuel generalizing st with
  | zero => simp [acceleratedLoop] at hout
  | succ fuel ih =>
    cases he : acceleratedStep S base O st with
    | stop a =>
      have ha : a=answer := by simpa only [acceleratedLoop,he,Option.some.injEq] using hout
      subst a
      rw [accelerated_step_stop_parameter S base O st answer he]
      simp only [acceleratedLoopQueries,he,List.append_nil]
      exact standard_query_in_accelerated_step S base O st
    | advance next =>
      have hh : acceleratedLoop S base O fuel next=some answer := by
        simpa only [acceleratedLoop,he] using hout
      have hm := ih next hh
      simpa only [acceleratedLoopQueries,he,List.mem_append] using Or.inr hm

theorem standard_output_queried (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (answer : IndexAnswer S base)
    (hout : standardSolveWithFuel S base O fuel = some answer) :
    answer.parameter S base ∈ standardQueriesWithFuel S base O fuel := by
  cases he : initialQuery S base O with
  | degree bound =>
    have ha : IndexAnswer.degree bound=answer := by
      simpa only [standardSolveWithFuel,he,Option.some.injEq] using hout
    subst answer
    exact List.mem_cons_self
  | iterate st =>
    cases hl : standardLoop S base O fuel st with
    | none => simp [standardSolveWithFuel,he,hl] at hout
    | some a =>
      have ha : IndexAnswer.density a=answer := by
        simpa only [standardSolveWithFuel,he,hl,Option.map_some,Option.some.injEq] using hout
      subst answer
      have hm := standard_loop_output_queried S base O fuel st a hl
      simpa only [IndexAnswer.parameter,standardQueriesWithFuel,he,List.mem_cons] using Or.inr hm

theorem accelerated_output_queried (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (answer : IndexAnswer S base)
    (hout : acceleratedSolveWithFuel S base O fuel = some answer) :
    answer.parameter S base ∈ acceleratedQueriesWithFuel S base O fuel := by
  cases he : initialQuery S base O with
  | degree bound =>
    have ha : IndexAnswer.degree bound=answer := by
      simpa only [acceleratedSolveWithFuel,he,Option.some.injEq] using hout
    subst answer
    exact List.mem_cons_self
  | iterate st =>
    cases hl : acceleratedLoop S base O fuel st with
    | none => simp [acceleratedSolveWithFuel,he,hl] at hout
    | some a =>
      have ha : IndexAnswer.density a=answer := by
        simpa only [acceleratedSolveWithFuel,he,hl,Option.map_some,Option.some.injEq] using hout
      subst answer
      have hm := accelerated_loop_output_queried S base O fuel st a hl
      simpa only [IndexAnswer.parameter,acceleratedQueriesWithFuel,he,List.mem_cons] using Or.inr hm

theorem standard_loop_queries_feasible (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) (p : StoredParameter)
    (hp : p ∈ standardLoopQueries S base O fuel st) : realValue base ≤ realValue p := by
  induction fuel generalizing st with
  | zero => simp [standardLoopQueries] at hp
  | succ fuel ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact standard_feasible S base st
    · cases he : standardStep S base O st with
      | stop a => simp only [he,List.not_mem_nil] at hp
      | advance next => rw [he] at hp; exact ih next hp

theorem accelerated_loop_queries_feasible (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) (p : StoredParameter)
    (hp : p ∈ acceleratedLoopQueries S base O fuel st) : realValue base ≤ realValue p := by
  induction fuel generalizing st with
  | zero => simp [acceleratedLoopQueries] at hp
  | succ fuel ih =>
    rcases List.mem_append.mp hp with hp | hp
    · rcases accelerated_step_query_shape S base O st p hp with rfl | rfl
      · exact standard_feasible S base st
      · exact reflection_feasible S base st
    · cases he : acceleratedStep S base O st with
      | stop a => simp only [he,List.not_mem_nil] at hp
      | advance next => rw [he] at hp; exact ih next hp

theorem standard_queries_feasible (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (p : StoredParameter) (hp : p ∈ standardQueriesWithFuel S base O fuel) :
    realValue base ≤ realValue p := by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact le_refl _
  · cases he : initialQuery S base O with
    | degree bound => simp only [he,List.not_mem_nil] at hp
    | iterate st => rw [he] at hp; exact standard_loop_queries_feasible S base O fuel st p hp

theorem accelerated_queries_feasible (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (p : StoredParameter) (hp : p ∈ acceleratedQueriesWithFuel S base O fuel) :
    realValue base ≤ realValue p := by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact le_refl _
  · cases he : initialQuery S base O with
    | degree bound => simp only [he,List.not_mem_nil] at hp
    | iterate st => rw [he] at hp; exact accelerated_loop_queries_feasible S base O fuel st p hp

end Paper2Math.BlossomNewton
