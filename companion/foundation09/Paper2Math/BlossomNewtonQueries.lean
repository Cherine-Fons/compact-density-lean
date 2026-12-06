import Paper2Math.BlossomNewtonRuns

/-! Complete initial-test wrappers and literal oracle-query traces. -/
noncomputable section
namespace Paper2Math.BlossomNewton
open Paper2
open Paper2Math.WYZReal

variable {α : Type*}

inductive IndexAnswer (S : Family α) (base : StoredParameter) where
  | degree (bound : ∀ x ∈ positiveDomain S, (S.A x : ℝ)/(S.B x : ℝ) ≤ realValue base)
  | density (answer : Answer S base)

def IndexAnswer.value (S : Family α) (base : StoredParameter) : IndexAnswer S base → ℝ
  | .degree _ => realValue base
  | .density answer => realValue answer.parameter

/-- Exact upper-epigraph characterization of max{degree value, whole-class
ratio maximum}, including an empty positive family. -/
theorem index_answer_characterization (S : Family α) (base : StoredParameter)
    (answer : IndexAnswer S base) (t : ℝ) :
    answer.value S base ≤ t ↔ realValue base ≤ t ∧
      ∀ x ∈ positiveDomain S, (S.A x : ℝ)/(S.B x : ℝ) ≤ t := by
  cases answer with
  | degree bound =>
    change realValue base ≤ t ↔ _
    exact ⟨fun ht => ⟨ht,fun x hx => le_trans (bound x hx) ht⟩,fun h => h.1⟩
  | density answer =>
    change realValue answer.parameter ≤ t ↔ _
    constructor
    · intro ht
      exact ⟨le_trans answer.feasible ht,fun x hx => le_trans (answer.maximal x hx) ht⟩
    · intro h
      rw [answer.attained]
      exact h.2 answer.witness ((mem_positive_domain S _).mpr ⟨answer.member,answer.positive⟩)

def standardSolveWithFuel (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) : Option (IndexAnswer S base) :=
  match initialQuery S base O with
  | .degree bound => some (.degree bound)
  | .iterate st => (standardLoop S base O fuel st).map IndexAnswer.density

def acceleratedSolveWithFuel (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) : Option (IndexAnswer S base) :=
  match initialQuery S base O with
  | .degree bound => some (.degree bound)
  | .iterate st => (acceleratedLoop S base O fuel st).map IndexAnswer.density

theorem standard_solver_terminates (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (M : Nat) (cs hs : List ℝ) (bits : α → List Bool)
    (hcs : cs.length=M) (hhs : hs.length=M) (hbits : ∀ x,(bits x).length=M)
    (hc : ∀ x,realBinaryDot cs (bits x)=realC S x)
    (hh : ∀ x,realBinaryDot hs (bits x)=realH S x) :
    ∃ answer, standardSolveWithFuel S base O (realIterationBound M)=some answer := by
  cases he : initialQuery S base O with
  | degree bound => exact ⟨.degree bound,by simp [standardSolveWithFuel,he]⟩
  | iterate st =>
    obtain ⟨answer,ha⟩ := standard_loop_terminates S base O M cs hs bits hcs hhs hbits hc hh st
    exact ⟨.density answer,by simp [standardSolveWithFuel,he,ha]⟩

theorem accelerated_solver_terminates (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (M : Nat) (cs hs : List ℝ) (bits : α → List Bool)
    (hcs : cs.length=M) (hhs : hs.length=M) (hbits : ∀ x,(bits x).length=M)
    (hc : ∀ x,realBinaryDot cs (bits x)=realC S x)
    (hh : ∀ x,realBinaryDot hs (bits x)=realH S x) :
    ∃ answer, acceleratedSolveWithFuel S base O (DKNVReal.acceleratedFuel M)=some answer := by
  cases he : initialQuery S base O with
  | degree bound => exact ⟨.degree bound,by simp [acceleratedSolveWithFuel,he]⟩
  | iterate st =>
    obtain ⟨answer,ha⟩ := accelerated_loop_terminates S base O M cs hs bits hcs hhs hbits hc hh st
    exact ⟨.density answer,by simp [acceleratedSolveWithFuel,he,ha]⟩

def acceleratedStepQueries (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : List StoredParameter :=
  let y := queryNonempty S base O (standardOf S base st)
    (standard_feasible S base st) (state_full_nonempty S base st)
  if rawResidual S (standardOf S base st) y.val=0 then [standardOf S base st]
  else [standardOf S base st,reflectionOf S base st]

def standardLoopQueries (S : Family α) (base : StoredParameter) (O : Oracle S base) :
    Nat → State S base → List StoredParameter
  | 0,_ => []
  | fuel+1,st =>
    standardOf S base st ::
      match standardStep S base O st with
      | .stop _ => []
      | .advance next => standardLoopQueries S base O fuel next

def acceleratedLoopQueries (S : Family α) (base : StoredParameter) (O : Oracle S base) :
    Nat → State S base → List StoredParameter
  | 0,_ => []
  | fuel+1,st =>
    acceleratedStepQueries S base O st ++
      match acceleratedStep S base O st with
      | .stop _ => []
      | .advance next => acceleratedLoopQueries S base O fuel next

def standardQueriesWithFuel (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) : List StoredParameter :=
  base :: match initialQuery S base O with
    | .degree _ => []
    | .iterate st => standardLoopQueries S base O fuel st

def acceleratedQueriesWithFuel (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) : List StoredParameter :=
  base :: match initialQuery S base O with
    | .degree _ => []
    | .iterate st => acceleratedLoopQueries S base O fuel st

theorem accelerated_step_query_shape (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) (p : StoredParameter) (hp : p ∈ acceleratedStepQueries S base O st) :
    p=standardOf S base st ∨ p=reflectionOf S base st := by
  dsimp only [acceleratedStepQueries] at hp
  split at hp <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  · exact Or.inl hp
  · exact hp

theorem accelerated_step_query_count (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : (acceleratedStepQueries S base O st).length ≤ 2 := by
  dsimp only [acceleratedStepQueries]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem standard_loop_query_count (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) : (standardLoopQueries S base O fuel st).length ≤ fuel := by
  induction fuel generalizing st with
  | zero => simp [standardLoopQueries]
  | succ fuel ih =>
    cases he : standardStep S base O st with
    | stop answer => simp [standardLoopQueries,he]
    | advance next =>
      have ht := ih next
      simp only [standardLoopQueries,he,List.length_cons]
      omega

theorem accelerated_loop_query_count (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) (st : State S base) : (acceleratedLoopQueries S base O fuel st).length ≤ 2*fuel := by
  induction fuel generalizing st with
  | zero => simp [acceleratedLoopQueries]
  | succ fuel ih =>
    have hq := accelerated_step_query_count S base O st
    cases he : acceleratedStep S base O st with
    | stop answer =>
      simp only [acceleratedLoopQueries,he,List.append_nil]
      omega
    | advance next =>
      have ht := ih next
      simp only [acceleratedLoopQueries,he,List.length_append]
      omega

theorem standard_query_count (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) : (standardQueriesWithFuel S base O fuel).length ≤ fuel+1 := by
  cases he : initialQuery S base O with
  | degree bound => simp [standardQueriesWithFuel,he]
  | iterate st =>
    have ht := standard_loop_query_count S base O fuel st
    simp only [standardQueriesWithFuel,he,List.length_cons]
    omega

theorem accelerated_query_count (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (fuel : Nat) : (acceleratedQueriesWithFuel S base O fuel).length ≤ 2*fuel+1 := by
  cases he : initialQuery S base O with
  | degree bound => simp [acceleratedQueriesWithFuel,he]
  | iterate st =>
    have ht := accelerated_loop_query_count S base O fuel st
    simp only [acceleratedQueriesWithFuel,he,List.length_cons]
    omega

theorem standard_query_rate (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (M : Nat) (hM : 0<M) :
    (standardQueriesWithFuel S base O (realIterationBound M)).length ≤ 401*M*M*(M.log2+1) := by
  have hc := standard_query_count S base O (realIterationBound M)
  have hb := real_iteration_bound_rate M hM
  have hp : 1 ≤ M*M*(M.log2+1) :=
    Nat.mul_pos (Nat.mul_pos hM hM) (by omega)
  nlinarith

theorem accelerated_query_rate (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (M : Nat) (hM : 0<M) :
    (acceleratedQueriesWithFuel S base O (DKNVReal.acceleratedFuel M)).length ≤
      100*M*(M.log2+1) := by
  have hc := accelerated_query_count S base O (DKNVReal.acceleratedFuel M)
  have hb := DKNVReal.accelerated_iteration_bound_rate M hM
  unfold DKNVReal.acceleratedIterationBound at hb
  nlinarith

end Paper2Math.BlossomNewton
