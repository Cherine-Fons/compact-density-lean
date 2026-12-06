import Paper2Math.BlossomNewtonGraphLoops

/-! Shared initial query at the attained degree bound, with immediate degree
exit on a nonnegative minimum (including every zero-denominator row). -/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2.UnitCost
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph

inductive CachedInitial {n : Nat} (G : CompactInstance n) where
  | degree (bound : ∀ x∈positiveDomain (family G),
      ((family G).A x:ℝ)/((family G).B x:ℝ)≤realValue (base G))
  | iterate (state : CachedState G)

def CachedInitial.erase {n : Nat} (G : CompactInstance n) : CachedInitial G → InitialResult (family G) (base G)
  | .degree bound => .degree bound
  | .iterate st => .iterate st.state

def initialCounted {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : p=base G) : Counted (CachedInitial G) :=
  let out := M.solveCounted p
  match hs : out.value with
  | none => ⟨.degree (by
      have he := M.refines p
      rw [hs] at he
      have hd := ((oracle G ha).none_iff p (by rw [hp])).mp he.symm
      intro x hx
      have hm := ((mem_positive_domain (family G) x).mp hx).1
      rw [hd] at hm
      exact False.elim (List.not_mem_nil hm)),out.operations+5⟩
  | some x =>
    let hm := (oracle G ha).correct p (by rw [hp]) (erasePair G x) (by
      have he := M.refines p
      rw [hs] at he
      exact he.symm)
    let rr := residual G p x
    if hn : rr.1<0 then
      ⟨.iterate ⟨p,x,hm,(residual_value G p x) ▸ hn,by rw [hp]⟩,out.operations+rr.2+8⟩
    else ⟨.degree (by
      intro y hy
      have hmin := hm.2 y ((mem_positive_domain (family G) y).mp hy).1
      rw [← hp]
      apply ratio_le_of_residual_nonnegative (family G) p y ((mem_positive_domain (family G) y).mp hy).2
      have hh := hn
      change ¬(residual G p x).1<0 at hh
      rw [residual_value] at hh
      omega),out.operations+rr.2+8⟩

theorem initial_counted_refines {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : p=base G) :
    ((initialCounted G ha M p hp).value).erase G=initialQuery (family G) (base G) (oracle G ha) := by
  subst p
  unfold initialCounted
  dsimp only
  split
  · rename_i hs
    have he := M.refines (base G)
    rw [hs] at he
    dsimp only [Option.map_none] at he
    unfold initialQuery
    split
    · rfl
    · rename_i z hz
      rw [← he] at hz
      contradiction
  · rename_i x hs
    have he := M.refines (base G)
    rw [hs] at he
    dsimp only [Option.map_some] at he
    have hright : initialQuery (family G) (base G) (oracle G ha)=
        (if hn : rawResidual (family G) (base G) (erasePair G x)<0 then
          .iterate ⟨base G,erasePair G x,(oracle G ha).correct _ (le_refl _) _ he.symm,hn,le_refl _⟩
        else .degree (by
          intro y hy
          have hm := (oracle G ha).correct _ (le_refl _) _ he.symm
          have hmin := hm.2 y ((mem_positive_domain (family G) y).mp hy).1
          apply ratio_le_of_residual_nonnegative (family G) (base G) y ((mem_positive_domain (family G) y).mp hy).2
          omega)) := by
      unfold initialQuery
      split
      · rename_i hz
        rw [← he] at hz
        contradiction
      · rename_i z hz
        have hx := Option.some.inj (he.trans hz)
        subst z
        rfl
    rw [hright]
    simp only [residual_value]
    split <;> rfl

theorem initial_counted_operations {n : Nat} (G : CompactInstance n) (ha : Active G) (M : Model G ha)
    (p : StoredParameter) (hp : p=base G) :
    (initialCounted G ha M p hp).operations≤M.operationBound+scalarBudget n G.support.length+13 := by
  have ho := M.operations_le p (by rw [hp])
  unfold initialCounted
  dsimp only
  split
  · dsimp only; omega
  · rename_i x hs
    have hr := residual_operations G p x
    split <;> dsimp only <;> omega

end Paper2Math.BlossomGraphCost
