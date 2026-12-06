import Paper2.WYZBilinear
import Paper2.WYZProgress
import Paper2.StandardIteration
import Paper2.SpecializedFractional

/-! A complete dimension-only bound for actual standard Newton runs.
Positive adjacent progress determinants form a two-step geometric chain on
the fixed 2M² ternary lift. The first source state contributes one extra item.
-/
namespace Paper2
namespace WYZ
open DKNV Fractional

def adjacentMap (f : α → α → β) : List α → List β
  | [] => []
  | [_] => []
  | a::b::xs => f a b :: adjacentMap f (b::xs)

theorem adjacent_map_length_bound (f : α → α → β) (xs : List α) :
    xs.length≤(adjacentMap f xs).length+1 := by
  cases xs with
  | nil => simp [adjacentMap]
  | cons a xs =>
    cases xs with
    | nil => simp [adjacentMap]
    | cons b bs =>
      have ih := adjacent_map_length_bound f (b::bs)
      simp only [adjacentMap,List.length_cons] at *
      omega
termination_by xs.length

theorem mem_adjacent_map (f : α → α → β) (xs : List α) (v : β)
    (hv : v∈adjacentMap f xs) : ∃ a b, v=f a b := by
  cases xs with
  | nil => simp [adjacentMap] at hv
  | cons a xs =>
    cases xs with
    | nil => simp [adjacentMap] at hv
    | cons b bs =>
      rcases List.mem_cons.mp hv with he | ht
      · exact ⟨a,b,he⟩
      · exact mem_adjacent_map f (b::bs) v ht
termination_by xs.length

theorem map_adjacent_map (f : α → α → β) (g : β → γ) (xs : List α) :
    (adjacentMap f xs).map g = adjacentMap (fun a b => g (f a b)) xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      simp only [adjacentMap,List.map_cons,map_adjacent_map f g (b::bs)]
termination_by xs.length

theorem adjacent_map_congr (f g : α → α → β) (he : ∀ a b, f a b=g a b)
    (xs : List α) : adjacentMap f xs=adjacentMap g xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      simp only [adjacentMap,he,adjacent_map_congr f g he (b::bs)]
termination_by xs.length

theorem standard_run_progress_positive (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h) (δ : Rat)
    (states : List (StandardState α)) (hr : StandardRun D c h δ states) :
    ∀ v∈adjacentMap (fun p q => progress c h p.2 q.2) states, 0<v := by
  induction hr with
  | nil => simp [adjacentMap]
  | @cons δ x states hx ht ih =>
    cases ht with
    | nil => simp [adjacentMap]
    | @cons _ y ys hy hrest =>
      intro v hv
      rcases List.mem_cons.mp hv with he | hm
      · rw [he]
        exact progress_positive D c h hp x y hx.1.1 hy
      · exact ih v hm

theorem standard_run_progress_chain (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h) (δ : Rat)
    (states : List (StandardState α)) (hr : StandardRun D c h δ states) :
    TwoStepChain (adjacentMap (fun p q => progress c h p.2 q.2) states) := by
  induction hr with
  | nil => trivial
  | @cons δ x states hx ht ih =>
    cases ht with
    | nil => trivial
    | @cons _ y ys hy ht' =>
      cases ht' with
      | nil => trivial
      | @cons _ z zs hz ht'' =>
        cases ht'' with
        | nil => trivial
        | @cons _ w ws hw ht''' =>
          exact ⟨standard_progress_two_step_halves D c h hp δ x y z w hx hy hz hw,ih⟩

def standardDimensionBound (M : Nat) : Nat := twoStepDimensionBound (2*M*M)+1

/-- Rational linear forms on a fixed binary encoding admit a support-only bound
for every actual nonterminal standard run. No external iteration bound, optimum,
coefficient-size bound, or tie-breaking assumption is a premise. -/
theorem standard_run_dimension_bound (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h)
    (M : Nat) (hM : 0<M) (cs hs : List Rat) (bits : α → List Bool)
    (hcs : cs.length=M) (hhs : hs.length=M) (hbits : ∀ x, (bits x).length=M)
    (hc : ∀ x, rationalBinaryDot cs (bits x)=c x)
    (hh : ∀ x, rationalBinaryDot hs (bits x)=h x)
    (δ : Rat) (states : List (StandardState α)) (hr : StandardRun D c h δ states) :
    states.length≤standardDimensionBound M := by
  let weights := bilinearWeights cs hs
  let rows := adjacentMap (fun p q : StandardState α =>
    bilinearRow cs hs (bits p.2) (bits q.2)) states
  have hidentity (p q : StandardState α) :
      ternaryDot weights (bilinearRow cs hs (bits p.2) (bits q.2)) =
        progress c h p.2 q.2 := by
    rw [show weights=bilinearWeights cs hs from rfl,
      bilinear_dot_identity _ _ _ _ (hcs.trans (hbits p.2).symm)
        (hhs.trans (hbits q.2).symm) ((hbits p.2).trans (hbits q.2).symm),hc,hc,hh,hh]
    rfl
  have hvalues : dotValues weights rows =
      adjacentMap (fun p q => progress c h p.2 q.2) states := by
    unfold dotValues rows
    rw [map_adjacent_map]
    exact adjacent_map_congr _ _ hidentity states
  have hpositive : ∀ row∈rows, 0<ternaryDot weights row := by
    intro row hrow
    have hm : ternaryDot weights row∈dotValues weights rows := List.mem_map.mpr ⟨row,hrow,rfl⟩
    rw [hvalues] at hm
    exact standard_run_progress_positive D c h hp δ states hr _ hm
  have hchain : TwoStepChain (dotValues weights rows) := by
    rw [hvalues]
    exact standard_run_progress_chain D c h hp δ states hr
  have hlength := two_step_sequence_length_bound_full (2*M*M)
    (Nat.mul_pos (Nat.mul_pos (by decide) hM) hM) weights rows
    (bilinear_weights_length cs hs M hcs hhs) (bilinear_weights_nonnegative cs hs)
    (by
      intro row hrow
      obtain ⟨p,q,rfl⟩ := mem_adjacent_map _ states row hrow
      exact bilinear_row_length cs hs (bits p.2) (bits q.2) M hcs hhs (hbits p.2) (hbits q.2))
    (by
      intro row hrow
      obtain ⟨p,q,rfl⟩ := mem_adjacent_map _ states row hrow
      exact bilinear_row_ternary cs hs (bits p.2) (bits q.2)) hpositive hchain
  have hl := adjacent_map_length_bound
    (fun p q : StandardState α => bilinearRow cs hs (bits p.2) (bits q.2)) states
  change states.length≤twoStepDimensionBound (2*M*M)+1
  change rows.length≤twoStepDimensionBound (2*M*M) at hlength
  change states.length≤rows.length+1 at hl
  omega

/-- The literal four branch forms instantiate the fixed binary-domain theorem. -/
theorem branch_standard_run_dimension_bound {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) (δ : Rat)
    (states : List (StandardState (Shore n)))
    (hr : StandardRun (branchShores G j)
      (fun U => (branchC G j U : Rat)) (fun U => (branchH G j U : Rat)) δ states) :
    states.length≤standardDimensionBound (incidenceDimension G) := by
  apply standard_run_dimension_bound (branchShores G j)
    (fun U => (branchC G j U : Rat)) (fun U => (branchH G j U : Rat))
    (branch_positive_rational_denominators G ha j)
    (incidenceDimension G) (by unfold incidenceDimension; omega)
    ((branchCCoefficients G j).map (fun (z : Int) => (z : Rat)))
    ((branchHCoefficients G j).map (fun (z : Int) => (z : Rat)))
    (fun U => (incidenceVector G U).val)
  · simpa only [List.length_map] using branch_c_coefficients_length G j
  · simpa only [List.length_map] using branch_h_coefficients_length G j
  · intro U
    exact (incidenceVector G U).property
  · intro U
    rw [rational_binary_dot_int_cast,branch_c_incidence_linear_form]
  · intro U
    rw [rational_binary_dot_int_cast,branch_h_incidence_linear_form]
  · exact hr

end WYZ
end Paper2
