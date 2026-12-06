import Paper2Math.BlossomNewtonGraphCost

/-! Counted cached-witness execution of the actual blossom Newton steps. -/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2.UnitCost
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph

structure Point {n : Nat} (G : CompactInstance n) (p : StoredParameter) where
  packed : PackedPair G
  minimizes : FullMinimizes (family G) p (erasePair G packed)

def Point.erase {n : Nat} (G : CompactInstance n) (p : StoredParameter) (x : Point G p) :
    {x : WholeClass.Pair G // FullMinimizes (family G) p x} := ⟨erasePair G x.packed,x.minimizes⟩

def query {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : realValue (base G) ≤ realValue p) (hne : (family G).domain ≠ []) :
    Counted (Point G p) :=
  let out := M.solveCounted p
  match hs : out.value with
  | none => False.elim (by
      have he := M.refines p
      rw [hs] at he
      exact hne (((oracle G ha).none_iff p hp).mp he.symm))
  | some x => ⟨⟨x,(oracle G ha).correct p hp (erasePair G x) (by
      have he := M.refines p
      rw [hs] at he
      exact he.symm)⟩,out.operations+3⟩

theorem query_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : realValue (base G) ≤ realValue p) (hne : (family G).domain ≠ []) :
    ((query G ha M p hp hne).value).erase G p = queryNonempty (family G) (base G) (oracle G ha) p hp hne := by
  unfold query
  dsimp only
  split
  · rename_i hs
    have he := M.refines p
    rw [hs] at he
    exact False.elim (hne (((oracle G ha).none_iff p hp).mp he.symm))
  · rename_i x hs
    have he := M.refines p
    rw [hs] at he
    simp only [Option.map_some] at he
    apply Subtype.ext
    change erasePair G x=(queryNonempty (family G) (base G) (oracle G ha) p hp hne).val
    unfold queryNonempty
    split
    · rename_i hz
      rw [hz] at he
      contradiction
    · rename_i z hz
      exact Option.some.inj (he.trans hz)

theorem query_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : realValue (base G) ≤ realValue p) (hne : (family G).domain ≠ []) :
    (query G ha M p hp hne).operations ≤ M.operationBound+3 := by
  have hb := M.operations_le p hp
  unfold query
  dsimp only
  split
  · rename_i hs
    have he := M.refines p
    rw [hs] at he
    exact False.elim (hne (((oracle G ha).none_iff p hp).mp he.symm))
  · exact Nat.add_le_add_right hb 3

structure CachedState {n : Nat} (G : CompactInstance n) where
  parameter : StoredParameter
  packed : PackedPair G
  minimizes : FullMinimizes (family G) parameter (erasePair G packed)
  negative : rawResidual (family G) parameter (erasePair G packed)<0
  feasible : realValue (base G)≤realValue parameter

def CachedState.state {n : Nat} {G : CompactInstance n} (st : CachedState G) : State (family G) (base G) :=
  ⟨st.parameter,erasePair G st.packed,st.minimizes,st.negative,st.feasible⟩

def cacheStandard {n : Nat} (G : CompactInstance n) (st : CachedState G)
    (y : Point G (standardOf (family G) (base G) st.state))
    (hz : rawResidual (family G) (standardOf (family G) (base G) st.state) (erasePair G y.packed)≠0) :
    CachedState G where
  parameter := standardOf (family G) (base G) st.state
  packed := y.packed
  minimizes := y.minimizes
  negative := (standardState (family G) (base G) st.state (y.erase G _) hz).negative
  feasible := standard_feasible (family G) (base G) st.state

def cacheReflected {n : Nat} (G : CompactInstance n) (st : CachedState G)
    (z : Point G (reflectionOf (family G) (base G) st.state))
    (hn : rawResidual (family G) (reflectionOf (family G) (base G) st.state) (erasePair G z.packed)<0) :
    CachedState G where
  parameter := reflectionOf (family G) (base G) st.state
  packed := z.packed
  minimizes := z.minimizes
  negative := hn
  feasible := reflection_feasible (family G) (base G) st.state

inductive CachedOutcome {n : Nat} (G : CompactInstance n) where
  | stop (answer : Answer (family G) (base G))
  | advance (state : CachedState G)

def CachedOutcome.erase {n : Nat} (G : CompactInstance n) : CachedOutcome G → Outcome (family G) (base G)
  | .stop answer => .stop answer
  | .advance st => .advance st.state

def standardStepCounted {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (st : CachedState G) : Counted (CachedOutcome G) :=
  let q := standardOf (family G) (base G) st.state
  let y := query G ha M q (standard_feasible (family G) (base G) st.state)
    (state_full_nonempty (family G) (base G) st.state)
  let rr := residual G q y.value.packed
  let charge := 4*(scalars G st.packed).2+y.operations+rr.2+15
  if hz : rr.1=0 then
    ⟨.stop (standardAnswer (family G) (base G) st.state (y.value.erase G q)
      ((residual_value G q y.value.packed).symm.trans hz)),charge⟩
  else
    ⟨.advance (cacheStandard G st y.value (by
        have hh := hz
        change (residual G q y.value.packed).1 ≠ 0 at hh
        rw [residual_value] at hh
        exact hh)),charge⟩

def acceleratedStepCounted {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (st : CachedState G) : Counted (CachedOutcome G) :=
  let q := standardOf (family G) (base G) st.state
  let y := query G ha M q (standard_feasible (family G) (base G) st.state)
    (state_full_nonempty (family G) (base G) st.state)
  let rr := residual G q y.value.packed
  let firstCharge := 4*(scalars G st.packed).2+y.operations+rr.2+15
  if hz : rr.1=0 then
    ⟨.stop (standardAnswer (family G) (base G) st.state (y.value.erase G q)
      ((residual_value G q y.value.packed).symm.trans hz)),firstCharge⟩
  else
    let r := reflectionOf (family G) (base G) st.state
    let z := query G ha M r (reflection_feasible (family G) (base G) st.state)
      (state_full_nonempty (family G) (base G) st.state)
    let rz := residual G r z.value.packed
    let charge := firstCharge+4*(scalars G st.packed).2+z.operations+rz.2+20
    if hn : rz.1<0 then
      ⟨.advance (cacheReflected G st z.value (by
          have hh := hn
          change (residual G r z.value.packed).1 < 0 at hh
          rw [residual_value] at hh
          exact hh)),charge⟩
    else
      ⟨.advance (cacheStandard G st y.value (by
        have hh := hz
        change (residual G q y.value.packed).1 ≠ 0 at hh
        rw [residual_value] at hh
        exact hh)),charge⟩

theorem standard_step_counted_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (st : CachedState G) :
    ((standardStepCounted G ha M st).value).erase G =
      standardStep (family G) (base G) (oracle G ha) st.state := by
  have hy := query_refines G ha M (standardOf (family G) (base G) st.state)
    (standard_feasible (family G) (base G) st.state) (state_full_nonempty (family G) (base G) st.state)
  unfold standardStepCounted standardStep
  dsimp only
  simp only [residual_value]
  rw [← hy]
  dsimp only [Point.erase]
  split
  · rename_i h
    erw [dite_eq_left h]
    rfl
  · rename_i h
    erw [dite_eq_right h]
    rfl

theorem accelerated_step_counted_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (st : CachedState G) :
    ((acceleratedStepCounted G ha M st).value).erase G =
      acceleratedStep (family G) (base G) (oracle G ha) st.state := by
  have hy := query_refines G ha M (standardOf (family G) (base G) st.state)
    (standard_feasible (family G) (base G) st.state) (state_full_nonempty (family G) (base G) st.state)
  have hz := query_refines G ha M (reflectionOf (family G) (base G) st.state)
    (reflection_feasible (family G) (base G) st.state) (state_full_nonempty (family G) (base G) st.state)
  unfold acceleratedStepCounted acceleratedStep
  dsimp only
  simp only [residual_value]
  rw [← hy,← hz]
  dsimp only [Point.erase]
  split
  · rename_i h
    erw [dite_eq_left h]
    rfl
  · rename_i h
    erw [dite_eq_right h]
    split
    · rename_i hr
      erw [dite_eq_left hr]
      rfl
    · rename_i hr
      erw [dite_eq_right hr]
      rfl

def roundBudget (C S : Nat) : Nat := 2*C+10*S+60

theorem standard_step_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (st : CachedState G) :
    (standardStepCounted G ha M st).operations ≤ roundBudget M.operationBound (scalarBudget n G.support.length) := by
  have hs := scalars_operations G st.packed
  have hy := query_operations G ha M (standardOf (family G) (base G) st.state)
    (standard_feasible (family G) (base G) st.state) (state_full_nonempty (family G) (base G) st.state)
  have hr := residual_operations G (standardOf (family G) (base G) st.state)
    (query G ha M (standardOf (family G) (base G) st.state)
      (standard_feasible (family G) (base G) st.state)
      (state_full_nonempty (family G) (base G) st.state)).value.packed
  unfold standardStepCounted
  dsimp only
  split <;> dsimp only <;> unfold roundBudget <;> omega

theorem accelerated_step_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (st : CachedState G) :
    (acceleratedStepCounted G ha M st).operations ≤ roundBudget M.operationBound (scalarBudget n G.support.length) := by
  have hs := scalars_operations G st.packed
  have hy := query_operations G ha M (standardOf (family G) (base G) st.state)
    (standard_feasible (family G) (base G) st.state) (state_full_nonempty (family G) (base G) st.state)
  have hr := residual_operations G (standardOf (family G) (base G) st.state)
    (query G ha M (standardOf (family G) (base G) st.state)
      (standard_feasible (family G) (base G) st.state)
      (state_full_nonempty (family G) (base G) st.state)).value.packed
  have hz := query_operations G ha M (reflectionOf (family G) (base G) st.state)
    (reflection_feasible (family G) (base G) st.state) (state_full_nonempty (family G) (base G) st.state)
  have hrz := residual_operations G (reflectionOf (family G) (base G) st.state)
    (query G ha M (reflectionOf (family G) (base G) st.state)
      (reflection_feasible (family G) (base G) st.state)
      (state_full_nonempty (family G) (base G) st.state)).value.packed
  unfold acceleratedStepCounted
  dsimp only
  split
  · dsimp only; unfold roundBudget; omega
  · split <;> dsimp only <;> unfold roundBudget <;> omega

end Paper2Math.BlossomGraphCost
