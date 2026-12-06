import Paper2Math.BlossomNewtonGraphRAM

/-! A single counted execution returns its output and the same query trace as
its proved mathematical adapter. The trace costs include its parameter
reconstruction and constant-length list construction. -/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2.UnitCost
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph

/-- A standard parameter contains two scalar forms. Charging four complete
scalar scans also covers reconstructing both parameters in a two-query trace. -/
def traceCharge {n : Nat} (G : CompactInstance n) (st : CachedState G) : Nat :=
  4*(scalars G st.packed).2+20

def traceBudget (C S : Nat) : Nat := roundBudget C S+4*S+20

def standardLoopCounted {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    Nat → CachedState G → Counted (Traced (Option (Answer (family G) (base G))))
  | 0,_ => ⟨⟨none,[]⟩,1⟩
  | fuel+1,st =>
    let step := standardStepCounted G ha M st
    let q := standardOf (family G) (base G) st.state
    match step.value with
    | .stop answer => ⟨⟨some answer,[q]⟩,step.operations+traceCharge G st⟩
    | .advance next =>
      let rest := standardLoopCounted G ha M fuel next
      ⟨⟨rest.value.value,q::rest.value.queries⟩,step.operations+traceCharge G st+rest.operations⟩

def acceleratedLoopCounted {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha) :
    Nat → CachedState G → Counted (Traced (Option (Answer (family G) (base G))))
  | 0,_ => ⟨⟨none,[]⟩,1⟩
  | fuel+1,st =>
    let step := acceleratedStepCounted G ha M st
    let q := standardOf (family G) (base G) st.state
    match step.value with
    | .stop answer => ⟨⟨some answer,[q]⟩,step.operations+traceCharge G st⟩
    | .advance next =>
      let r := reflectionOf (family G) (base G) st.state
      let rest := acceleratedLoopCounted G ha M fuel next
      ⟨⟨rest.value.value,q::r::rest.value.queries⟩,step.operations+traceCharge G st+rest.operations⟩

theorem standard_loop_counted_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (fuel : Nat) (st : CachedState G) :
    (standardLoopCounted G ha M fuel st).value.value=standardLoop (family G) (base G) (oracle G ha) fuel st.state ∧
    (standardLoopCounted G ha M fuel st).value.queries=standardLoopQueries (family G) (base G) (oracle G ha) fuel st.state := by
  induction fuel generalizing st with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    have hs := standard_step_counted_refines G ha M st
    cases he : (standardStepCounted G ha M st).value with
    | stop answer =>
      have hh : standardStep (family G) (base G) (oracle G ha) st.state=.stop answer := by
        rw [← hs,he]; rfl
      simp only [standardLoopCounted,he,standardLoop,standardLoopQueries,hh]
      constructor <;> trivial
    | advance next =>
      have hh : standardStep (family G) (base G) (oracle G ha) st.state=.advance next.state := by
        rw [← hs,he]; rfl
      simp only [standardLoopCounted,he,standardLoop,standardLoopQueries,hh]
      exact ⟨(ih next).1,congrArg (List.cons (standardOf (family G) (base G) st.state)) (ih next).2⟩

theorem accelerated_queries_outcome {n : Nat} (G : CompactInstance n) (ha : Active G)
    (st : State (family G) (base G)) :
    acceleratedStepQueries (family G) (base G) (oracle G ha) st=
      match acceleratedStep (family G) (base G) (oracle G ha) st with
      | .stop _ => [standardOf (family G) (base G) st]
      | .advance _ => [standardOf (family G) (base G) st,reflectionOf (family G) (base G) st] := by
  unfold acceleratedStepQueries acceleratedStep
  dsimp only
  split_ifs <;> rfl

theorem accelerated_loop_counted_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (fuel : Nat) (st : CachedState G) :
    (acceleratedLoopCounted G ha M fuel st).value.value=acceleratedLoop (family G) (base G) (oracle G ha) fuel st.state ∧
    (acceleratedLoopCounted G ha M fuel st).value.queries=acceleratedLoopQueries (family G) (base G) (oracle G ha) fuel st.state := by
  induction fuel generalizing st with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    have hs := accelerated_step_counted_refines G ha M st
    cases he : (acceleratedStepCounted G ha M st).value with
    | stop answer =>
      have hh : acceleratedStep (family G) (base G) (oracle G ha) st.state=.stop answer := by
        rw [← hs,he]; rfl
      simp only [acceleratedLoopCounted,he,acceleratedLoop,acceleratedLoopQueries,
        accelerated_queries_outcome,hh,List.append_nil]
      constructor <;> trivial
    | advance next =>
      have hh : acceleratedStep (family G) (base G) (oracle G ha) st.state=.advance next.state := by
        rw [← hs,he]; rfl
      simp only [acceleratedLoopCounted,he,acceleratedLoop,acceleratedLoopQueries,
        accelerated_queries_outcome,hh,List.cons_append,List.nil_append]
      exact ⟨(ih next).1,congrArg (List.cons (standardOf (family G) (base G) st.state))
        (congrArg (List.cons (reflectionOf (family G) (base G) st.state)) (ih next).2)⟩

theorem trace_charge_bound {n : Nat} (G : CompactInstance n) (st : CachedState G) :
    traceCharge G st≤4*scalarBudget n G.support.length+20 := by
  have hs := scalars_operations G st.packed
  unfold traceCharge
  omega

theorem standard_loop_counted_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (fuel : Nat) (st : CachedState G) :
    (standardLoopCounted G ha M fuel st).operations≤fuel*traceBudget M.operationBound (scalarBudget n G.support.length)+1 := by
  induction fuel generalizing st with
  | zero => simp [standardLoopCounted]
  | succ fuel ih =>
    have hs := standard_step_operations G ha M st
    have ht := trace_charge_bound G st
    simp only [standardLoopCounted]
    split
    · dsimp only; unfold traceBudget; nlinarith
    · rename_i next he
      have hi := ih next
      dsimp only
      unfold traceBudget at *
      nlinarith

theorem accelerated_loop_counted_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (fuel : Nat) (st : CachedState G) :
    (acceleratedLoopCounted G ha M fuel st).operations≤fuel*traceBudget M.operationBound (scalarBudget n G.support.length)+1 := by
  induction fuel generalizing st with
  | zero => simp [acceleratedLoopCounted]
  | succ fuel ih =>
    have hs := accelerated_step_operations G ha M st
    have ht := trace_charge_bound G st
    simp only [acceleratedLoopCounted]
    split
    · dsimp only; unfold traceBudget; nlinarith
    · rename_i next he
      have hi := ih next
      dsimp only
      unfold traceBudget at *
      nlinarith

end Paper2Math.BlossomGraphCost
