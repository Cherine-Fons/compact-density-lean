import Paper2.GraphEndpointReduction
import Paper2.ShoreCapacity

/-!
Fixed-shore endpoint maximization in the concrete compact graph representation.

The shore capacity, internal multiplicity, boundary multiplicity, integer count
coordinates, parity, and rational objective now all refer to the same instance.
Global optimization over shores, expanded-copy equivalence, the vertex-degree
sum bridge, and all algorithmic complexity bounds are outside this module.
-/

namespace Paper2

/-- An admissible compact pair in the ordered boundary-list representation. -/
def CompactAdmissible {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) : Prop :=
  shoreNonempty U ∧
    FixedShoreSelection G.support U (shoreCapacity G U : Int) ys

/-- The exact ratio of a compact pair; admissibility supplies positive denominator. -/
def compactPairDensity {n : Nat} (G : CompactInstance n)
    (U : Shore n) (ys : List Int) : Rat :=
  boundaryVectorDensity G.support U (shoreCapacity G U : Int) ys

/-- For a fixed shore with an admissible selection, some admissible selection at
the least or greatest feasible boundary total maximizes the exact rational ratio. -/
theorem fixed_shore_endpoint_maximum {n : Nat} (G : CompactInstance n)
    (U : Shore n) (hne : ∃ ys : List Int, CompactAdmissible G U ys) :
    ∃ best : List Int, CompactAdmissible G U best ∧
      (best.sum = lowerEndpoint (shoreCapacity G U : Int) ∨
        best.sum = upperEndpoint (shoreCapacity G U : Int)
          (boundaryMultiplicity G.support U : Int)) ∧
      ∀ ys : List Int, CompactAdmissible G U ys →
        compactPairDensity G U ys ≤ compactPairDensity G U best := by
  obtain ⟨ys₀, hU, hys₀⟩ := hne
  have hcap := shore_capacity_pos G U hU
  have hs : 1 ≤ (shoreCapacity G U : Int) := by omega
  obtain ⟨best, hb, he, hmax⟩ := graph_boundary_endpoint_maximum G.support U
    (shoreCapacity G U : Int) hs ⟨ys₀, hys₀⟩
  refine ⟨best, ⟨hU, hb⟩, he, ?_⟩
  intro ys hys
  exact hmax ys hys.2

/-- The exceptional H2 ratio follows from positive vertex capacities and looplessness. -/
theorem compact_h2_value {n : Nat} (G : CompactInstance n) (U : Shore n)
    (hs : shoreCapacity G U = 1) (ys : List Int) (hy : ys.sum = 2) :
    compactPairDensity G U ys = 2 := by
  have he := internal_multiplicity_zero_of_capacity_one G U hs
  unfold compactPairDensity boundaryVectorDensity
  rw [hs, he, hy]
  exact density_h2_value

/-- Every graph shore satisfying the H2 side conditions has an admissible
boundary selection of the stated value two. -/
theorem compact_h2_selection_exists {n : Nat} (G : CompactInstance n)
    (U : Shore n) (hU : shoreNonempty U) (hs : shoreCapacity G U = 1)
    (hb : 2 ≤ boundaryMultiplicity G.support U) :
    ∃ ys : List Int, CompactAdmissible G U ys ∧ ys.sum = 2 ∧
      compactPairDensity G U ys = 2 := by
  have hfeas : scalarFeasible (shoreCapacity G U : Int)
      (boundaryMultiplicity G.support U : Int) 2 := by
    rw [hs]
    apply (feasible_at_two_when_capacity_one _).mpr
    omega
  obtain ⟨ys, hys, hsum⟩ := scalar_feasible_has_fixed_shore_selection G.support U
    (shoreCapacity G U : Int) 2 hfeas
  exact ⟨ys, ⟨hU, hys⟩, hsum, compact_h2_value G U hs ys hsum⟩

end Paper2
