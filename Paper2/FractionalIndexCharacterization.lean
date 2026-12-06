import Paper2.ExpandedIndexNormalization
import Paper2.FractionalWitnesses

/-!
Visible boundary of the remaining matching-polytope sufficiency theorem.

The fractional index below is the attained minimum of the genuine rational
covering problem over expanded f-matchings, as defined in FractionalColoring.
The degree and odd-pair lower bounds have already been proved. The hypothesis
HasFloorBoundCover asks for the missing opposite direction: a feasible cover
whose total is no larger than the maximum of degree and floor-normalized
expanded-copy density. It is an explicit proposition, not an axiom, and this
module does not prove it universally or obtain it from the definition of an
index. Every index-equality theorem here exposes this hypothesis.
-/

namespace Paper2

/-- The matching-polytope upper-bound obligation, stated as the existence of
an actual rational fractional coloring, not an assumed equality of indices. -/
def HasFloorBoundCover {n : Nat} (G : CompactInstance n) : Prop :=
  ∃ w : FractionalColoringWeights G.support,
    IsFractionalColoring G.support G.capacity w ∧
    coloringTotal w ≤ max (degreeBound G) (expandedFloorGamma G)

theorem active_floor_bound_cover_attains_degree_density {n : Nat}
    (G : CompactInstance n) (ha : Active G) (hupper : HasFloorBoundCover G) :
    ∃ w : FractionalColoringWeights G.support,
      IsFractionalColoring G.support G.capacity w ∧
      coloringTotal w=max (degreeBound G) (globalDensity G) := by
  obtain ⟨w,hw,ht⟩ := hupper
  rw [active_expanded_floor_normalization G ha] at ht
  exact ⟨w,hw,Rat.le_antisymm ht (fractional_coloring_degree_density_bound G w hw)⟩

/-- Conditional closure with a visible feasible-cover upper-bound hypothesis. -/
theorem active_fractional_index_of_floor_bound_cover {n : Nat}
    (G : CompactInstance n) (ha : Active G) (hupper : HasFloorBoundCover G) :
    IsFractionalIndex G.support G.capacity (max (degreeBound G) (globalDensity G)) := by
  obtain ⟨w,hw,ht⟩ := active_floor_bound_cover_attains_degree_density G ha hupper
  exact fractional_index_of_attaining_cover G w hw ht

/-- This equivalence records exactly the outstanding sufficiency obligation.
It supplies no universal proof of either side. -/
theorem active_fractional_index_iff_floor_bound_cover {n : Nat}
    (G : CompactInstance n) (ha : Active G) :
    IsFractionalIndex G.support G.capacity (max (degreeBound G) (globalDensity G)) ↔
      HasFloorBoundCover G := by
  constructor
  · intro hindex
    obtain ⟨w,hw,ht,_⟩ := hindex
    refine ⟨w,hw,?_⟩
    rw [ht,active_expanded_floor_normalization G ha]
    exact Rat.le_refl
  · exact active_fractional_index_of_floor_bound_cover G ha

theorem active_fractional_index_value_of_floor_bound_cover {n : Nat}
    (G : CompactInstance n) (ha : Active G) (t : Rat)
    (ht : IsFractionalIndex G.support G.capacity t) (hupper : HasFloorBoundCover G) :
    t=max (degreeBound G) (globalDensity G) :=
  fractional_index_unique G.support G.capacity t _ ht
    (active_fractional_index_of_floor_bound_cover G ha hupper)

end Paper2
