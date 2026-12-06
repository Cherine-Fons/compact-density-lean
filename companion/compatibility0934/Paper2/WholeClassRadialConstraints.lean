import Paper2.WholeClassIndex
import Paper2.WholeClassResidual
import Paper2.MatchingPolytopeBoundary

/-!
At degree-feasible radial points, all whole-class odd blossom inequalities
are equivalent to the standalone-density threshold, and they imply every
actual-copy matching-polytope constraint. The latter implication uses the
proved endpoint/normalization arguments, without importing compact-polytope
sufficiency as an assumption.
-/

namespace Paper2.WholeClass

theorem positive_pair_slack_nonnegative_iff {n : Nat} (G : CompactInstance n)
    (p : Pair G) (hp : WPlus G p) (t : Rat) (ht : 0 < t) :
    0 ≤ slack G p t ↔ ratio G p ≤ t := by
  have hb : 0 < (B G p : Rat) := Rat.intCast_pos.mpr hp.2
  have h2t : (0:Rat) < 2*t := Rat.mul_pos (by decide) ht
  have hs := slack_residual_identity G p hp.1 t ht
  have hr : ratio G p * (B G p : Rat) = (A G p : Rat) := by
    unfold ratio
    rw [Rat.divInt_eq_div, Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  constructor
  · intro hz
    have hm := Rat.mul_nonneg (Rat.le_of_lt h2t) hz
    rw [hs] at hm
    apply Rat.le_of_mul_le_mul_right (c := (B G p : Rat)) ?_ hb
    rw [hr]
    exact (Rat.le_iff_sub_nonneg _ _).mpr hm
  · intro hrle
    have hm := Rat.mul_le_mul_of_nonneg_right hrle (Rat.le_of_lt hb)
    rw [hr] at hm
    apply Rat.le_of_mul_le_mul_left (c := (2:Rat)*t) ?_ h2t
    rw [Rat.mul_zero, hs]
    exact (Rat.le_iff_sub_nonneg _ _).mp hm

theorem full_slack_nonnegative_iff_gamma {n : Nat} (G : CompactInstance n)
    (t : Rat) (ht : 0 < t) :
    (∀ p, OddPair G p → 0 ≤ slack G p t) ↔ gamma G ≤ t := by
  constructor
  · intro h
    cases hb : bestPair G with
    | none => simpa only [gamma, hb] using Rat.le_of_lt ht
    | some p =>
      have hp := best_pair_positive G p hb
      have hh := (positive_pair_slack_nonnegative_iff G p hp t ht).mp (h p hp.1)
      simpa only [gamma, hb] using hh
  · intro hg p hp
    rcases odd_pair_partition G p hp with hpos | hz
    · exact (positive_pair_slack_nonnegative_iff G p hpos t ht).mpr
        (Rat.le_trans (gamma_dominates G p hpos) hg)
    · rw [zero_pair_slack G p hz t ht]
      exact Rat.le_refl

/-- On the radial oracle's range, whole-class constraints capture precisely
the same threshold as the full modified-density family. -/
theorem whole_class_radial_threshold {n : Nat} (G : CompactInstance n) (ha : Active G)
    (t : Rat) (hD : degreeBound G ≤ t) :
    (∀ p, OddPair G p → 0 ≤ slack G p t) ↔ globalDensity G ≤ t := by
  have h1 := active_degree_bound_ge_one G ha
  have ht : 0 < t := by grind
  rw [full_slack_nonnegative_iff_gamma G t ht]
  have he := active_whole_class_index_envelope G ha
  constructor
  · intro hg
    have hh := density_le_degree_gamma G h1
    grind
  · intro hd
    exact Rat.le_trans (gamma_le_density G) hd

/-- Every expanded-copy constraint follows at the same radial point. This
supplies the radial specialization of the compact blossom description. -/
theorem whole_class_constraints_give_copy_polytope_constraints {n : Nat}
    (G : CompactInstance n) (ha : Active G) (t : Rat) (hD : degreeBound G ≤ t)
    (hwhole : ∀ p, OddPair G p → 0 ≤ slack G p t) :
    MatchingPolytopeConstraints G (uniformCopyVector G.support t) := by
  have hd := (whole_class_radial_threshold G ha t hD).mp hwhole
  have he := active_expanded_floor_normalization G ha
  have hgamma : expandedFloorGamma G ≤ t := by grind
  exact uniform_matching_polytope_constraints G t
    (Rat.le_trans (active_degree_bound_ge_one G ha) hD) hD hgamma

end Paper2.WholeClass
