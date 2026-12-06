import Paper2Math.BlossomNewtonOutput

/-!
One evaluation of each step returns its result together with its oracle-query
trace. This connects query counts to a paired implementation, rather than
running the solver and a separately recomputed trace. Arithmetic costs of an
individual oracle and local scalar evaluations are a separate model.
-/
noncomputable section
namespace Paper2Math.BlossomNewton
open Paper2

variable {α : Type*}

structure Traced (β : Type*) where
  value : β
  queries : List StoredParameter

def standardStepRun (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : Traced (Outcome S base) :=
  let q := standardOf S base st
  let y := queryNonempty S base O q (standard_feasible S base st) (state_full_nonempty S base st)
  if hz : rawResidual S q y.val=0 then
    ⟨.stop (standardAnswer S base st y hz),[q]⟩
  else ⟨.advance (standardState S base st y hz),[q]⟩

def acceleratedStepRun (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : Traced (Outcome S base) :=
  let q := standardOf S base st
  let y := queryNonempty S base O q (standard_feasible S base st) (state_full_nonempty S base st)
  if hz : rawResidual S q y.val=0 then
    ⟨.stop (standardAnswer S base st y hz),[q]⟩
  else
    let r := reflectionOf S base st
    let z := queryNonempty S base O r (reflection_feasible S base st) (state_full_nonempty S base st)
    if hn : rawResidual S r z.val<0 then
      ⟨.advance (reflectedState S base st z hn),[q,r]⟩
    else ⟨.advance (standardState S base st y hz),[q,r]⟩

theorem standard_step_run_refines (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : (standardStepRun S base O st).value=standardStep S base O st := by
  unfold standardStepRun standardStep
  dsimp only
  split <;> rfl

theorem standard_step_run_queries (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : (standardStepRun S base O st).queries=[standardOf S base st] := by
  unfold standardStepRun
  dsimp only
  split <;> rfl

theorem accelerated_step_run_refines (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : (acceleratedStepRun S base O st).value=acceleratedStep S base O st := by
  unfold acceleratedStepRun acceleratedStep
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem accelerated_step_run_queries (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : (acceleratedStepRun S base O st).queries=acceleratedStepQueries S base O st := by
  unfold acceleratedStepRun acceleratedStepQueries
  dsimp only
  split
  · rfl
  · split <;> rfl

def standardLoopRun (S : Family α) (base : StoredParameter) (O : Oracle S base) :
    Nat → State S base → Traced (Option (Answer S base))
  | 0,_ => ⟨none,[]⟩
  | fuel+1,st =>
    let step := standardStepRun S base O st
    match step.value with
    | .stop answer => ⟨some answer,step.queries⟩
    | .advance next =>
      let rest := standardLoopRun S base O fuel next
      ⟨rest.value,step.queries++rest.queries⟩

def acceleratedLoopRun (S : Family α) (base : StoredParameter) (O : Oracle S base) :
    Nat → State S base → Traced (Option (Answer S base))
  | 0,_ => ⟨none,[]⟩
  | fuel+1,st =>
    let step := acceleratedStepRun S base O st
    match step.value with
    | .stop answer => ⟨some answer,step.queries⟩
    | .advance next =>
      let rest := acceleratedLoopRun S base O fuel next
      ⟨rest.value,step.queries++rest.queries⟩

theorem standard_loop_run_refines (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) :
    (standardLoopRun S base O fuel st).value=standardLoop S base O fuel st ∧
      (standardLoopRun S base O fuel st).queries=standardLoopQueries S base O fuel st := by
  induction fuel generalizing st with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    simp only [standardLoopRun,standard_step_run_refines,standardLoop,standardLoopQueries]
    cases he : standardStep S base O st with
    | stop answer => simp only [standard_step_run_queries]; constructor <;> trivial
    | advance next =>
      simp only [standard_step_run_queries,List.singleton_append]
      exact ⟨(ih next).1,congrArg (List.cons (standardOf S base st)) (ih next).2⟩

theorem accelerated_loop_run_refines (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) :
    (acceleratedLoopRun S base O fuel st).value=acceleratedLoop S base O fuel st ∧
      (acceleratedLoopRun S base O fuel st).queries=acceleratedLoopQueries S base O fuel st := by
  induction fuel generalizing st with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    simp only [acceleratedLoopRun,accelerated_step_run_refines,acceleratedLoop,acceleratedLoopQueries]
    cases he : acceleratedStep S base O st with
    | stop answer => simp only [accelerated_step_run_queries,List.append_nil]; constructor <;> trivial
    | advance next =>
      simp only [accelerated_step_run_queries]
      exact ⟨(ih next).1,congrArg (List.append (acceleratedStepQueries S base O st)) (ih next).2⟩

def standardRun (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) : Traced (Option (IndexAnswer S base)) :=
  match initialQuery S base O with
  | .degree bound => ⟨some (.degree bound),[base]⟩
  | .iterate st =>
    let rest := standardLoopRun S base O fuel st
    ⟨rest.value.map IndexAnswer.density,base::rest.queries⟩

def acceleratedRun (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) : Traced (Option (IndexAnswer S base)) :=
  match initialQuery S base O with
  | .degree bound => ⟨some (.degree bound),[base]⟩
  | .iterate st =>
    let rest := acceleratedLoopRun S base O fuel st
    ⟨rest.value.map IndexAnswer.density,base::rest.queries⟩

theorem standard_run_refines (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) :
    (standardRun S base O fuel).value=standardSolveWithFuel S base O fuel ∧
      (standardRun S base O fuel).queries=standardQueriesWithFuel S base O fuel := by
  unfold standardRun standardSolveWithFuel standardQueriesWithFuel
  cases initialQuery S base O with
  | degree bound => exact ⟨rfl,rfl⟩
  | iterate st =>
    exact ⟨congrArg (Option.map IndexAnswer.density) (standard_loop_run_refines S base O fuel st).1,
      congrArg (List.cons base) (standard_loop_run_refines S base O fuel st).2⟩

theorem accelerated_run_refines (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) :
    (acceleratedRun S base O fuel).value=acceleratedSolveWithFuel S base O fuel ∧
      (acceleratedRun S base O fuel).queries=acceleratedQueriesWithFuel S base O fuel := by
  unfold acceleratedRun acceleratedSolveWithFuel acceleratedQueriesWithFuel
  cases initialQuery S base O with
  | degree bound => exact ⟨rfl,rfl⟩
  | iterate st =>
    exact ⟨congrArg (Option.map IndexAnswer.density) (accelerated_loop_run_refines S base O fuel st).1,
      congrArg (List.cons base) (accelerated_loop_run_refines S base O fuel st).2⟩

end Paper2Math.BlossomNewton
