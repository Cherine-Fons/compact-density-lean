import Paper2.FractionalDegree
import Paper2.ActiveEmpty

/-!
The odd/even reconciliation of the modified density and the floor-normalized
set-pair parameter. The latter is independently defined by finite enumeration
of shores and possible boundary totals. This is reference mathematics, not an
implementation that enumerates quantities proportional to binary multiplicity.

No fractional coloring characterization is assumed or defined by this module.
The proved identity is between two explicit maxima of degree/density terms.
-/

namespace Paper2

open scoped Rat

def FloorAdmissible {n : Nat} (G : CompactInstance n) (U : Shore n) (ys : List Int) : Prop :=
  shoreNonempty U ∧ GraphIntegerBoundaryCounts G.support U ys ∧
    2 ≤ (shoreCapacity G U : Int)+ys.sum

def FloorScalarAdmissible {n : Nat} (G : CompactInstance n) (U : Shore n) (x : Int) : Prop :=
  shoreNonempty U ∧ 0 ≤ x ∧ x ≤ (boundaryMultiplicity G.support U : Int) ∧
    2 ≤ (shoreCapacity G U : Int)+x

def floorScalarDensity (s e x : Int) : Rat := (e+x) /. ((s+x)/2)

def floorPairDensity {n : Nat} (G : CompactInstance n) (U : Shore n) (ys : List Int) : Rat :=
  floorScalarDensity (shoreCapacity G U : Int) (internalMultiplicity G.support U : Int) ys.sum

theorem floor_scalar_denominator_positive (s x : Int) (h : 2 ≤ s+x) :
    0 < (s+x)/2 := by omega

theorem floor_admissible_scalar {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hy : FloorAdmissible G U ys) : FloorScalarAdmissible G U ys.sum := by
  have hb := (graph_integer_boundary_total_realizable_iff G.support U ys.sum).mpr
    ⟨ys,hy.2.1,rfl⟩
  exact ⟨hy.1,hb.1,hb.2,hy.2.2⟩

theorem floor_scalar_has_counts {n : Nat} (G : CompactInstance n) (U : Shore n)
    (x : Int) (hx : FloorScalarAdmissible G U x) :
    ∃ ys, FloorAdmissible G U ys ∧ ys.sum=x := by
  obtain ⟨ys,hy,hxys⟩ := (graph_integer_boundary_total_realizable_iff G.support U x).mp
    ⟨hx.2.1,hx.2.2.1⟩
  exact ⟨ys,⟨hx.1,hy,by simpa [hxys] using hx.2.2.2⟩,hxys⟩

theorem compact_admissible_is_floor_admissible {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : CompactAdmissible G U ys) :
    FloorAdmissible G U ys :=
  ⟨hy.1,hy.2.1,by have := hy.2.2.2; omega⟩

theorem odd_floor_admissible_is_compact {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) (hy : FloorAdmissible G U ys)
    (hodd : ((shoreCapacity G U : Int)+ys.sum)%2=1) : CompactAdmissible G U ys :=
  ⟨hy.1,hy.2.1,hodd,by have := hy.2.2; omega⟩

/-- An odd total gives exactly the modified-density denominator. -/
theorem floor_scalar_odd_identity (s e x : Int) (ht : 2 ≤ s+x) (hodd : (s+x)%2=1) :
    floorScalarDensity s e x = scalarDensity s e x := by
  have hh := floor_scalar_denominator_positive s x ht
  have hd : 0 < s+x-1 := by omega
  have he : 2*((s+x)/2)=s+x-1 := by omega
  have hprod : (e+x)*(s+x-1)=2*(e+x)*((s+x)/2) := by
    rw [← he]
    ac_rfl
  apply Rat.le_antisymm
  · apply (positive_fractions_le_iff _ _ _ _ hh hd).mpr
    omega
  · apply (positive_fractions_le_iff _ _ _ _ hd hh).mpr
    omega

theorem floor_pair_odd_identity {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hy : FloorAdmissible G U ys)
    (hodd : ((shoreCapacity G U : Int)+ys.sum)%2=1) :
    floorPairDensity G U ys = compactPairDensity G U ys :=
  floor_scalar_odd_identity _ _ _ hy.2.2 hodd

/-- The even-total estimate uses only degree domination and a degree ratio at
least one. It does not need an active inequality at every individual vertex. -/
theorem even_floor_scalar_bound (s e b d x p q : Int)
    (hq : 0 < q) (hpq : q ≤ p) (hx : 0 ≤ x) (hxb : x ≤ b)
    (hid : d=2*e+b) (hdeg : d*q ≤ p*s)
    (ht : 2 ≤ s+x) (heven : (s+x)%2=0) :
    floorScalarDensity s e x ≤ p /. q := by
  have hh := floor_scalar_denominator_positive s x ht
  have he : 2*((s+x)/2)=s+x := by omega
  have h₁ := Int.mul_nonneg (show 0 ≤ b-x by omega) (show 0 ≤ q by omega)
  have h₂ := Int.mul_nonneg hx (show 0 ≤ p-q by omega)
  have hgap : p*(s+x)-2*((e+x)*q) = (p*s-d*q)+(b-x)*q+x*(p-q) := by
    rw [hid]
    grind
  have hnonneg : 0 ≤ p*(s+x)-2*((e+x)*q) := by omega
  have hhalf : p*(s+x)=2*(p*((s+x)/2)) := by
    calc
      p*(s+x) = p*(2*((s+x)/2)) := congrArg (fun z : Int => p*z) he.symm
      _ = 2*(p*((s+x)/2)) := by ac_rfl
  rw [hhalf] at hnonneg
  apply (positive_fractions_le_iff _ _ _ _ hh hq).mpr
  omega

theorem even_floor_pair_le_degree_bound {n : Nat} (G : CompactInstance n)
    (hD : 1 ≤ degreeBound G) (U : Shore n) (ys : List Int)
    (hy : FloorAdmissible G U ys)
    (heven : ((shoreCapacity G U : Int)+ys.sum)%2=0) :
    floorPairDensity G U ys ≤ degreeBound G := by
  obtain ⟨w,hw⟩ := degree_bound_attained G
  have hf : 0 < (G.capacity w : Int) := by have := G.capacity_pos w; omega
  have hratio : 1 /. (1 : Int) ≤ (vertexDegree G.support w : Int) /. (G.capacity w : Int) := by
    rw [← hw] at hD
    exact hD
  have hcross := (positive_fractions_le_iff 1 (vertexDegree G.support w : Int)
    1 (G.capacity w : Int) (by decide) hf).mp hratio
  have hs := floor_admissible_scalar G U ys hy
  have hd := shore_degree_identity G.support U
  have hi : (shoreDegreeSum G.support U : Int) =
      2*(internalMultiplicity G.support U : Int)+(boundaryMultiplicity G.support U : Int) := by omega
  rw [← hw]
  exact even_floor_scalar_bound _ _ _ _ _ _ _ hf (by omega) hs.2.1 hs.2.2.1 hi
    (shore_degree_cross_bound G U w hw) hy.2.2 heven

theorem floor_pair_le_degree_density_max {n : Nat} (G : CompactInstance n)
    (hD : 1 ≤ degreeBound G) (U : Shore n) (ys : List Int)
    (hy : FloorAdmissible G U ys) :
    floorPairDensity G U ys ≤ max (degreeBound G) (globalDensity G) := by
  by_cases hodd : ((shoreCapacity G U : Int)+ys.sum)%2=1
  · have hc := odd_floor_admissible_is_compact G U ys hy hodd
    rw [floor_pair_odd_identity G U ys hy hodd]
    have hm := globalDensity_dominates G U ys hc
    grind
  · have heven : ((shoreCapacity G U : Int)+ys.sum)%2=0 := by omega
    have hm := even_floor_pair_le_degree_bound G hD U ys hy heven
    grind

abbrev FloorPair (n : Nat) := Shore n × Int

def floorPairScore {n : Nat} (G : CompactInstance n) (p : FloorPair n) : Rat :=
  floorScalarDensity (shoreCapacity G p.1 : Int) (internalMultiplicity G.support p.1 : Int) p.2

/-- Reference enumeration of all boundary totals. Its size may depend on Q;
it is never used by the strongly polynomial executable index wrapper. -/
def allFloorPairs {n : Nat} (G : CompactInstance n) : List (FloorPair n) :=
  (allShores n).flatMap fun U =>
    (List.range (boundaryMultiplicity G.support U+1)).map fun (x : Nat) => (U,(x : Int))

theorem mem_all_floor_pairs_iff {n : Nat} (G : CompactInstance n) (U : Shore n) (x : Int) :
    (U,x) ∈ allFloorPairs G ↔ 0 ≤ x ∧ x ≤ (boundaryMultiplicity G.support U : Int) := by
  constructor
  · intro h
    obtain ⟨V,_,hV⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hV
    have hU : V=U := congrArg Prod.fst he
    have hx : (y : Int)=x := congrArg Prod.snd he
    subst V
    have hnat := List.mem_range.mp hy
    omega
  · intro hx
    apply List.mem_flatMap.mpr
    refine ⟨U,mem_allShores U,List.mem_map.mpr ⟨x.toNat,?_,?_⟩⟩
    · apply List.mem_range.mpr
      omega
    · have he : (x.toNat : Int)=x := by omega
      simp [he]

noncomputable def floorCandidates {n : Nat} (G : CompactInstance n) : List (FloorPair n) := by
  classical
  exact (allFloorPairs G).filter fun p => decide (FloorScalarAdmissible G p.1 p.2)

theorem mem_floor_candidates_iff {n : Nat} (G : CompactInstance n) (U : Shore n) (x : Int) :
    (U,x) ∈ floorCandidates G ↔ FloorScalarAdmissible G U x := by
  classical
  simp only [floorCandidates,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨(mem_all_floor_pairs_iff G U x).mpr ⟨h.2.1,h.2.2.1⟩,h⟩

theorem floor_family_nonempty {n : Nat} (G : CompactInstance n) :
    ∃ U x, FloorScalarAdmissible G U x := by
  have hp := shore_capacity_pos G (wholeShore n) (whole_shore_nonempty G)
  have hq := total_multiplicity_pos G
  have hs : 2 ≤ shoreCapacity G (wholeShore n) := by
    by_cases h : 2 ≤ shoreCapacity G (wholeShore n)
    · exact h
    · have he : shoreCapacity G (wholeShore n)=1 := by omega
      have hz := internal_multiplicity_zero_of_capacity_one G (wholeShore n) he
      rw [whole_shore_internal_multiplicity] at hz
      omega
  exact ⟨wholeShore n,0,whole_shore_nonempty G,by omega,by omega,by omega⟩

noncomputable def floorBestPair {n : Nat} (G : CompactInstance n) : Option (FloorPair n) :=
  finiteArgmax (floorPairScore G) (floorCandidates G)

noncomputable def floorGamma {n : Nat} (G : CompactInstance n) : Rat :=
  match floorBestPair G with
  | none => 0
  | some p => floorPairScore G p

theorem floor_best_pair_exists {n : Nat} (G : CompactInstance n) :
    ∃ p, floorBestPair G = some p := by
  cases h : floorBestPair G with
  | some p => exact ⟨p,rfl⟩
  | none =>
    have hn := (finiteArgmax_none_iff (floorPairScore G) (floorCandidates G)).mp h
    obtain ⟨U,x,hx⟩ := floor_family_nonempty G
    have hm := (mem_floor_candidates_iff G U x).mpr hx
    simp [hn] at hm

theorem floor_best_pair_admissible {n : Nat} (G : CompactInstance n) (p : FloorPair n)
    (hp : floorBestPair G=some p) : FloorScalarAdmissible G p.1 p.2 :=
  (mem_floor_candidates_iff G p.1 p.2).mp
    (finiteArgmax_mem (floorPairScore G) (floorCandidates G) p hp)

theorem floor_gamma_dominates_scalar {n : Nat} (G : CompactInstance n) (U : Shore n)
    (x : Int) (hx : FloorScalarAdmissible G U x) : floorPairScore G (U,x) ≤ floorGamma G := by
  obtain ⟨p,hp⟩ := floor_best_pair_exists G
  have hm := finiteArgmax_dominates (floorPairScore G) (floorCandidates G) p hp (U,x)
    ((mem_floor_candidates_iff G U x).mpr hx)
  simpa only [floorGamma,hp] using hm

theorem floor_gamma_dominates {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hy : FloorAdmissible G U ys) : floorPairDensity G U ys ≤ floorGamma G :=
  floor_gamma_dominates_scalar G U ys.sum (floor_admissible_scalar G U ys hy)

theorem floor_gamma_attained {n : Nat} (G : CompactInstance n) :
    ∃ U ys, FloorAdmissible G U ys ∧ floorPairDensity G U ys = floorGamma G := by
  obtain ⟨p,hp⟩ := floor_best_pair_exists G
  obtain ⟨ys,hy,hys⟩ := floor_scalar_has_counts G p.1 p.2 (floor_best_pair_admissible G p hp)
  refine ⟨p.1,ys,hy,?_⟩
  simp only [floorPairDensity,hys,floorGamma,hp,floorPairScore]

theorem floor_pair_density_nonnegative {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hy : FloorAdmissible G U ys) : 0 ≤ floorPairDensity G U ys := by
  have hx := (floor_admissible_scalar G U ys hy).2.1
  apply (Rat.divInt_nonneg_iff_of_pos_right
    (floor_scalar_denominator_positive _ _ hy.2.2)).mpr
  omega

theorem floor_gamma_nonnegative {n : Nat} (G : CompactInstance n) : 0 ≤ floorGamma G := by
  obtain ⟨U,ys,hy,he⟩ := floor_gamma_attained G
  rw [← he]
  exact floor_pair_density_nonnegative G U ys hy

theorem compact_density_le_floor_gamma {n : Nat} (G : CompactInstance n) (U : Shore n)
    (ys : List Int) (hy : CompactAdmissible G U ys) :
    compactPairDensity G U ys ≤ floorGamma G := by
  have hf := compact_admissible_is_floor_admissible G U ys hy
  rw [← floor_pair_odd_identity G U ys hf hy.2.2.1]
  exact floor_gamma_dominates G U ys hf

theorem global_density_le_floor_gamma {n : Nat} (G : CompactInstance n) :
    globalDensity G ≤ floorGamma G := by
  classical
  by_cases hne : ∃ U ys, CompactAdmissible G U ys
  · obtain ⟨U,ys,hy,he⟩ := globalDensity_attained G hne
    rw [← he]
    exact compact_density_le_floor_gamma G U ys hy
  · rw [globalDensity_of_empty G hne]
    exact floor_gamma_nonnegative G

theorem floor_gamma_le_degree_density_max {n : Nat} (G : CompactInstance n)
    (hD : 1 ≤ degreeBound G) : floorGamma G ≤ max (degreeBound G) (globalDensity G) := by
  obtain ⟨U,ys,hy,he⟩ := floor_gamma_attained G
  rw [← he]
  exact floor_pair_le_degree_density_max G hD U ys hy

/-- Exact odd/even normalization for every instance whose fractional maximum
degree is at least one, including an empty odd-pair family. -/
theorem floor_normalization_of_degree_ge_one {n : Nat} (G : CompactInstance n)
    (hD : 1 ≤ degreeBound G) :
    max (degreeBound G) (floorGamma G) = max (degreeBound G) (globalDensity G) := by
  have h₁ := global_density_le_floor_gamma G
  have h₂ := floor_gamma_le_degree_density_max G hD
  grind

theorem active_floor_normalization {n : Nat} (G : CompactInstance n) (ha : Active G) :
    max (degreeBound G) (floorGamma G) = max (degreeBound G) (globalDensity G) :=
  floor_normalization_of_degree_ge_one G (active_degree_bound_ge_one G ha)

end Paper2
