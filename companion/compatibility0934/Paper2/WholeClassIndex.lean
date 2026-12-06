import Paper2.WholeClassDomain
import Paper2.IndexNormalization

/-!
An elementary endpoint proof of Appendix B's whole-class index envelope.
The partial endpoint types are bounded by the fractional maximum degree,
except when they are already empty/full boundary selections. This derives
max(Delta,Gamma_w)=max(Delta,density) without an additional imported compact
capacitated-polytope theorem.
-/

namespace Paper2.WholeClass

open scoped Rat

def emptyPair {n : Nat} (G : CompactInstance n) (U : Shore n) : Pair G :=
  (U, fun _ => false)

def boundaryPair {n : Nat} (G : CompactInstance n) (U : Shore n) : Pair G :=
  (U, fun i => edgeCrosses U (edgeAt G i))

theorem empty_pair_selected_q {n : Nat} (G : CompactInstance n) (U : Shore n) :
    selectedQ G (emptyPair G U) = 0 := by
  have he : (List.finRange G.support.length).filter (fun _ => false) = [] :=
    List.filter_eq_nil_iff.mpr (by intro i hi; decide)
  simp [selectedQ, emptyPair, he]

theorem boundary_pair_selected_q {n : Nat} (G : CompactInstance n) (U : Shore n) :
    selectedQ G (boundaryPair G U) = boundaryMultiplicity G.support U := by
  have hh := sum_boundary_capacities G.support U
  unfold boundaryCapacities at hh
  rw [← boundary_index_map] at hh
  simpa only [selectedQ, boundaryPair, List.map_map, Function.comp_def] using hh

theorem empty_pair_boundary {n : Nat} (G : CompactInstance n) (U : Shore n) :
    BoundarySelected G (emptyPair G U) := by
  intro i hi
  simp [emptyPair] at hi

theorem boundary_pair_boundary {n : Nat} (G : CompactInstance n) (U : Shore n) :
    BoundarySelected G (boundaryPair G U) := by intro i hi; exact hi

/-- The two genuinely whole-class endpoint totals are dominated by Gamma_w. -/
theorem zero_or_boundary_total_le_gamma {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys)
    (hx : ys.sum = 0 ∨ ys.sum = (boundaryMultiplicity G.support U : Int)) :
    compactPairDensity G U ys ≤ gamma G := by
  rcases hx with hx | hx
  · have hp : WPlus G (emptyPair G U) := by
      refine ⟨⟨hy.1, empty_pair_boundary G U, ?_⟩, ?_⟩
      · change ((shoreCapacity G U : Int) + (selectedQ G (emptyPair G U) : Int)) % 2 = 1
        rw [empty_pair_selected_q]
        simpa only [hx, Int.natCast_zero] using hy.2.2.1
      · unfold B
        rw [empty_pair_selected_q]
        have ht := hy.2.2.2
        change 0 < (shoreCapacity G U : Int) + (0 : Nat) - 1
        omega
    have hm := gamma_dominates G (emptyPair G U) hp
    have he : ratio G (emptyPair G U) = compactPairDensity G U ys := by
      unfold ratio A B
      rw [empty_pair_selected_q]
      change scalarDensity (shoreCapacity G U : Int) (internalMultiplicity G.support U : Int) 0 = _
      simp only [compactPairDensity, boundaryVectorDensity, hx]
    rw [he] at hm
    exact hm
  · have hp : WPlus G (boundaryPair G U) := by
      refine ⟨⟨hy.1, boundary_pair_boundary G U, ?_⟩, ?_⟩
      · change ((shoreCapacity G U : Int) + (selectedQ G (boundaryPair G U) : Int)) % 2 = 1
        rw [boundary_pair_selected_q]
        simpa only [hx] using hy.2.2.1
      · unfold B
        rw [boundary_pair_selected_q]
        have ht := hy.2.2.2
        change 0 < (shoreCapacity G U : Int) + (boundaryMultiplicity G.support U : Int) - 1
        omega
    have hm := gamma_dominates G (boundaryPair G U) hp
    have he : ratio G (boundaryPair G U) = compactPairDensity G U ys := by
      unfold ratio A B
      rw [boundary_pair_selected_q]
      change scalarDensity (shoreCapacity G U : Int) (internalMultiplicity G.support U : Int)
        (boundaryMultiplicity G.support U : Int) = _
      simp only [compactPairDensity, boundaryVectorDensity, hx]
    rw [he] at hm
    exact hm

private theorem partial_lower_scalar_bound (s e b d p q : Int)
    (hs : 0 < s) (hb : 2 ≤ b) (hq : 0 < q)
    (hid : d = 2*e+b) (hd : d*q ≤ p*s) :
    scalarDensity s e 1 ≤ p /. q := by
  unfold scalarDensity
  have hd0 : 0 < s+1-1 := by omega
  rw [positive_fractions_le_iff _ _ _ _ hd0 hq]
  have hh := Int.mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ q by omega)
  have hid' : p*(s+1-1)-2*(e+1)*q = (p*s-d*q)+(b-2)*q := by rw [hid]; grind
  omega

private theorem partial_upper_scalar_bound (s e b d p q : Int)
    (hden : 0 < s+b-2) (hb : 2 ≤ b) (hq : 0 < q) (hpq : q ≤ p)
    (hid : d = 2*e+b) (hd : d*q ≤ p*s) :
    scalarDensity s e (b-1) ≤ p /. q := by
  unfold scalarDensity
  have hd0 : 0 < s+(b-1)-1 := by omega
  rw [positive_fractions_le_iff _ _ _ _ hd0 hq]
  have hh := Int.mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ p-q by omega)
  have hid' : p*(s+(b-1)-1)-2*(e+(b-1))*q = (p*s-d*q)+(b-2)*(p-q) := by rw [hid]; grind
  omega

private theorem lower_one_le_degree {n : Nat} (G : CompactInstance n) (U : Shore n)
    (hU : shoreNonempty U) (ys : List Int) (hx : ys.sum=1)
    (hb : 2 ≤ boundaryMultiplicity G.support U) : compactPairDensity G U ys ≤ degreeBound G := by
  obtain ⟨w, hw⟩ := degree_bound_attained G
  have hdeg := shore_degree_cross_bound G U w hw
  have hid := shore_degree_identity G.support U
  have hs := shore_capacity_pos G U hU
  have hq := G.capacity_pos w
  rw [← hw]
  change scalarDensity (shoreCapacity G U : Int) (internalMultiplicity G.support U : Int) ys.sum ≤ _
  rw [hx]
  apply partial_lower_scalar_bound _ _ (boundaryMultiplicity G.support U : Int)
    (shoreDegreeSum G.support U : Int) _ _ (by omega) (by omega) (by omega) (by omega) hdeg

private theorem upper_before_boundary_le_degree {n : Nat} (G : CompactInstance n)
    (hD : 1 ≤ degreeBound G) (U : Shore n) (ys : List Int)
    (hy : CompactAdmissible G U ys)
    (hx : ys.sum = (boundaryMultiplicity G.support U : Int)-1)
    (hb : 2 ≤ boundaryMultiplicity G.support U) : compactPairDensity G U ys ≤ degreeBound G := by
  obtain ⟨w, hw⟩ := degree_bound_attained G
  have hdeg := shore_degree_cross_bound G U w hw
  have hid := shore_degree_identity G.support U
  have hq : 0 < (G.capacity w : Int) := by have := G.capacity_pos w; omega
  have hpq : (G.capacity w : Int) ≤ (vertexDegree G.support w : Int) := by
    rw [← hw] at hD
    have hcross := (positive_fractions_le_iff 1 (vertexDegree G.support w : Int)
      1 (G.capacity w : Int) (by decide) hq).mp hD
    omega
  have ht := hy.2.2.2
  rw [← hw]
  change scalarDensity (shoreCapacity G U : Int) (internalMultiplicity G.support U : Int) ys.sum ≤ _
  rw [hx]
  apply partial_upper_scalar_bound _ _ (boundaryMultiplicity G.support U : Int)
    (shoreDegreeSum G.support U : Int) _ _ (by omega) (by omega) hq hpq (by omega) hdeg

private theorem h2_le_degree {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hs : shoreCapacity G U = 1) (hx : ys.sum = 2)
    (hb : 2 ≤ boundaryMultiplicity G.support U) : compactPairDensity G U ys ≤ degreeBound G := by
  rw [compact_h2_value G U hs ys hx]
  have hdeg := shore_degree_ratio_bound G U
  have hi := internal_multiplicity_zero_of_capacity_one G U hs
  have hid := shore_degree_identity G.support U
  have hd : shoreDegreeSum G.support U = boundaryMultiplicity G.support U := by omega
  rw [hs, hd] at hdeg
  have hbr : (2 : Rat) ≤ (boundaryMultiplicity G.support U : Rat) := by exact_mod_cast hb
  change (boundaryMultiplicity G.support U : Rat) ≤ degreeBound G * 1 at hdeg
  rw [Rat.mul_one] at hdeg
  exact Rat.le_trans hbr hdeg

theorem endpoint_le_degree_gamma {n : Nat} (G : CompactInstance n)
    (hD : 1 ≤ degreeBound G) (U : Shore n) (ys : List Int)
    (hy : CompactAdmissible G U ys)
    (hep : ys.sum = lowerEndpoint (shoreCapacity G U : Int) ∨
      ys.sum = upperEndpoint (shoreCapacity G U : Int) (boundaryMultiplicity G.support U : Int)) :
    compactPairDensity G U ys ≤ max (degreeBound G) (gamma G) := by
  have hs : 1 ≤ (shoreCapacity G U : Int) := by have := shore_capacity_pos G U hy.1; omega
  have hf := fixed_shore_selection_scalar_feasible hy.2
  rcases hep with hlo | hhi
  · rcases lower_endpoint_cases hs hf with h0 | h1 | h2
    · have hx : ys.sum=0 := hlo.trans h0.2.2
      have hh := zero_or_boundary_total_le_gamma G U ys hy (Or.inl hx)
      grind
    · have hx : ys.sum=1 := hlo.trans h1.2.2
      by_cases hb : boundaryMultiplicity G.support U=1
      · have hh := zero_or_boundary_total_le_gamma G U ys hy (Or.inr (by omega))
        grind
      · have htwo : 2 ≤ boundaryMultiplicity G.support U := by have := h1.2.1; omega
        have hh := lower_one_le_degree G U hy.1 ys hx htwo
        grind
    · have hcap : shoreCapacity G U=1 := by have := h2.1; omega
      have hx : ys.sum=2 := hlo.trans h2.2.2
      have hh := h2_le_degree G U ys hcap hx (by have := h2.2.1; omega)
      grind
  · rcases upper_endpoint_cases hf with h0 | h1
    · have hx : ys.sum=(boundaryMultiplicity G.support U : Int) := hhi.trans h0.2.2
      have hh := zero_or_boundary_total_le_gamma G U ys hy (Or.inr hx)
      grind
    · have hx : ys.sum=(boundaryMultiplicity G.support U : Int)-1 := hhi.trans h1.2.2.2
      by_cases hb : boundaryMultiplicity G.support U=1
      · have hh := zero_or_boundary_total_le_gamma G U ys hy (Or.inl (by omega))
        grind
      · have htwo : 2 ≤ boundaryMultiplicity G.support U := by have := h1.2.1; omega
        have hh := upper_before_boundary_le_degree G hD U ys hy hx htwo
        grind

theorem pair_le_degree_gamma {n : Nat} (G : CompactInstance n)
    (hD : 1 ≤ degreeBound G) (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    compactPairDensity G U ys ≤ max (degreeBound G) (gamma G) := by
  obtain ⟨zs, hz, he, hm⟩ := fixed_shore_endpoint_maximum G U ⟨ys, hy⟩
  exact Rat.le_trans (hm ys hy) (endpoint_le_degree_gamma G hD U zs hz he)

theorem density_le_degree_gamma {n : Nat} (G : CompactInstance n)
    (hD : 1 ≤ degreeBound G) : globalDensity G ≤ max (degreeBound G) (gamma G) := by
  classical
  by_cases he : ∃ U ys, CompactAdmissible G U ys
  · obtain ⟨U, ys, hy, hr⟩ := globalDensity_attained G he
    rw [← hr]
    exact pair_le_degree_gamma G hD U ys hy
  · rw [globalDensity_of_empty G he]
    have hg := gamma_nonnegative G
    grind

/-- The whole-class and standalone-density formulas give exactly the same index. -/
theorem whole_class_index_envelope {n : Nat} (G : CompactInstance n)
    (hD : 1 ≤ degreeBound G) :
    max (degreeBound G) (gamma G) = max (degreeBound G) (globalDensity G) := by
  have hg := gamma_le_density G
  have hd := density_le_degree_gamma G hD
  grind

theorem active_whole_class_index_envelope {n : Nat} (G : CompactInstance n) (ha : Active G) :
    max (degreeBound G) (gamma G) = max (degreeBound G) (globalDensity G) :=
  whole_class_index_envelope G (active_degree_bound_ge_one G ha)

/-- Above the degree threshold the standalone density is attained by a genuine
whole-class admissible pair. -/
theorem above_degree_whole_class_attainment {n : Nat} (G : CompactInstance n)
    (ha : Active G) (hstrict : degreeBound G < globalDensity G) :
    gamma G = globalDensity G ∧ ∃ p : Pair G, WPlus G p ∧ ratio G p = globalDensity G := by
  have he := active_whole_class_index_envelope G ha
  have hg := gamma_le_density G
  have heq : gamma G = globalDensity G := by grind
  refine ⟨heq, ?_⟩
  have hp : 0 < gamma G := by
    have hd := active_degree_bound_ge_one G ha
    grind
  cases hb : bestPair G with
  | none => simp [gamma, hb] at hp
  | some p =>
    refine ⟨p, best_pair_positive G p hb, ?_⟩
    simpa only [gamma, hb] using heq

end Paper2.WholeClass
