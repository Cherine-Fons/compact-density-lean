import Paper2Math.BlossomNewtonModel

/-! The concrete stored-pair blossom Newton adapters. A standard zero exit
returns its retained generating pair. A reflected zero is rejected. -/
noncomputable section
namespace Paper2Math.BlossomNewton
open Paper2
open Paper2Math.WYZReal

variable {α : Type*}

theorem state_full_nonempty (S : Family α) (base : StoredParameter) (st : State S base) :
    S.domain ≠ [] := by
  intro he
  have hm := st.minimizes.1
  rw [he] at hm
  exact List.not_mem_nil hm

def standardOf (S : Family α) (base : StoredParameter) (st : State S base) : StoredParameter :=
  standardParameter S st.witness (state_positive S base st)

theorem standard_feasible (S : Family α) (base : StoredParameter) (st : State S base) :
    realValue base ≤ realValue (standardOf S base st) :=
  le_trans st.feasible (le_of_lt (state_standard_increases S base st))

def reflectionOf (S : Family α) (base : StoredParameter) (st : State S base) : StoredParameter :=
  reflectedParameter st.parameter (standardOf S base st)

theorem reflection_feasible (S : Family α) (base : StoredParameter) (st : State S base) :
    realValue base ≤ realValue (reflectionOf S base st) := by
  have hs := state_standard_increases S base st
  have hb := st.feasible
  rw [reflectionOf,reflected_real_value]
  change realValue st.parameter < realValue (standardOf S base st) at hs
  linarith

theorem standard_minimum_nonpositive (S : Family α) (base : StoredParameter)
    (st : State S base) (y : {x : α // FullMinimizes S (standardOf S base st) x}) :
    rawResidual S (standardOf S base st) y.val ≤ 0 := by
  have hm := y.property.2 st.witness st.minimizes.1
  have hz := standard_residual_self S st.witness (state_positive S base st)
  change rawResidual S (standardOf S base st) st.witness=0 at hz
  omega

def standardAnswer (S : Family α) (base : StoredParameter) (st : State S base)
    (y : {x : α // FullMinimizes S (standardOf S base st) x})
    (hz : rawResidual S (standardOf S base st) y.val=0) : Answer S base where
  parameter := standardOf S base st
  witness := st.witness
  member := st.minimizes.1
  positive := state_positive S base st
  attained := standard_real_value S st.witness (state_positive S base st)
  maximal := by
    intro v hv
    have hm := y.property.2 v ((mem_positive_domain S v).mp hv).1
    apply ratio_le_of_residual_nonnegative S _ v ((mem_positive_domain S v).mp hv).2
    omega
  feasible := standard_feasible S base st

def standardState (S : Family α) (base : StoredParameter) (st : State S base)
    (y : {x : α // FullMinimizes S (standardOf S base st) x})
    (hz : rawResidual S (standardOf S base st) y.val≠0) : State S base where
  parameter := standardOf S base st
  witness := y.val
  minimizes := y.property
  negative := by have hn := standard_minimum_nonpositive S base st y; omega
  feasible := standard_feasible S base st

def reflectedState (S : Family α) (base : StoredParameter) (st : State S base)
    (z : {x : α // FullMinimizes S (reflectionOf S base st) x})
    (hn : rawResidual S (reflectionOf S base st) z.val<0) : State S base where
  parameter := reflectionOf S base st
  witness := z.val
  minimizes := z.property
  negative := hn
  feasible := reflection_feasible S base st

inductive Outcome (S : Family α) (base : StoredParameter) where
  | stop (answer : Answer S base)
  | advance (state : State S base)

def standardStep (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : Outcome S base :=
  let y := queryNonempty S base O (standardOf S base st)
    (standard_feasible S base st) (state_full_nonempty S base st)
  if hz : rawResidual S (standardOf S base st) y.val=0 then
    .stop (standardAnswer S base st y hz)
  else .advance (standardState S base st y hz)

def acceleratedStep (S : Family α) (base : StoredParameter) (O : Oracle S base)
    (st : State S base) : Outcome S base :=
  let y := queryNonempty S base O (standardOf S base st)
    (standard_feasible S base st) (state_full_nonempty S base st)
  if hz : rawResidual S (standardOf S base st) y.val=0 then
    .stop (standardAnswer S base st y hz)
  else
    let z := queryNonempty S base O (reflectionOf S base st)
      (reflection_feasible S base st) (state_full_nonempty S base st)
    if hn : rawResidual S (reflectionOf S base st) z.val<0 then
      .advance (reflectedState S base st z hn)
    else .advance (standardState S base st y hz)

def standardLoop (S : Family α) (base : StoredParameter) (O : Oracle S base) :
    Nat → State S base → Option (Answer S base)
  | 0,_ => none
  | fuel+1,st =>
    match standardStep S base O st with
    | .stop answer => some answer
    | .advance next => standardLoop S base O fuel next

def acceleratedLoop (S : Family α) (base : StoredParameter) (O : Oracle S base) :
    Nat → State S base → Option (Answer S base)
  | 0,_ => none
  | fuel+1,st =>
    match acceleratedStep S base O st with
    | .stop answer => some answer
    | .advance next => acceleratedLoop S base O fuel next

/-- Both routes share the same exact initial degree-bound test. The degree
case asserts that no positive-denominator candidate beats the base value. -/
inductive InitialResult (S : Family α) (base : StoredParameter) where
  | degree (bound : ∀ x ∈ positiveDomain S, (S.A x : ℝ)/(S.B x : ℝ) ≤ realValue base)
  | iterate (state : State S base)

def initialQuery (S : Family α) (base : StoredParameter) (O : Oracle S base) :
    InitialResult S base :=
  match he : O.solve base with
  | none => .degree (by
      intro x hx
      have hm := ((mem_positive_domain S x).mp hx).1
      have hd := (O.none_iff base (le_refl _)).mp he
      rw [hd] at hm
      exact False.elim (List.not_mem_nil hm))
  | some x =>
    let hm := O.correct base (le_refl _) x he
    if hn : rawResidual S base x<0 then
      .iterate ⟨base,x,hm,hn,le_refl _⟩
    else .degree (by
      intro y hy
      have hmin := hm.2 y ((mem_positive_domain S y).mp hy).1
      apply ratio_le_of_residual_nonnegative S base y ((mem_positive_domain S y).mp hy).2
      omega)

end Paper2Math.BlossomNewton
