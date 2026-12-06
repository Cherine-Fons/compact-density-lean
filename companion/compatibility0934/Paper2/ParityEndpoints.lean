import Paper2.EndpointOrder

/-!
Complete scalar parity-endpoint reduction.

The parameters are s = shore capacity, e = internal multiplicity, and
b = boundary multiplicity. This module proves the scalar reduction with a
rational-valued objective. Realization by graph boundary vectors and the
graph implication s = 1 -> e = 0 remain separate graph obligations.
-/

namespace Paper2

open scoped Rat

/-- The selected-total feasible set used in the fixed-shore argument. -/
def scalarFeasible (s b x : Int) : Prop :=
  0 ≤ x ∧ x ≤ b ∧ (s + x) % 2 = 1 ∧ 3 ≤ s + x

/-- The least feasible parity total, provided the feasible set is nonempty. -/
def lowerEndpoint (s : Int) : Int :=
  if s % 2 = 0 then 1 else if s = 1 then 2 else 0

/-- The greatest feasible parity total, provided the feasible set is nonempty. -/
def upperEndpoint (s b : Int) : Int :=
  if (s + b) % 2 = 1 then b else b - 1

theorem lower_endpoint_feasible {s b x : Int} (hs : 1 ≤ s)
    (hx : scalarFeasible s b x) : scalarFeasible s b (lowerEndpoint s) := by
  unfold scalarFeasible at *
  unfold lowerEndpoint
  split
  · omega
  · split <;> omega

theorem lower_endpoint_le {s b x : Int}
    (hx : scalarFeasible s b x) : lowerEndpoint s ≤ x := by
  unfold scalarFeasible at hx
  unfold lowerEndpoint
  split
  · omega
  · split <;> omega

theorem upper_endpoint_feasible {s b x : Int}
    (hx : scalarFeasible s b x) : scalarFeasible s b (upperEndpoint s b) := by
  unfold scalarFeasible at *
  unfold upperEndpoint
  split <;> omega

theorem le_upper_endpoint {s b x : Int}
    (hx : scalarFeasible s b x) : x ≤ upperEndpoint s b := by
  unfold scalarFeasible at hx
  unfold upperEndpoint
  split <;> omega

/-- Exact L0 side conditions, with the inherent nonnegative boundary count. -/
theorem feasible_at_boundary_iff (s b : Int) (hb : 0 ≤ b) :
    scalarFeasible s b b ↔ (s + b) % 2 = 1 ∧ 3 ≤ s + b := by
  unfold scalarFeasible
  omega

/-- Exact L1 side conditions. -/
theorem feasible_before_boundary_iff (s b : Int) :
    scalarFeasible s b (b - 1) ↔
      (s + b) % 2 = 0 ∧ 1 ≤ b ∧ 4 ≤ s + b := by
  unfold scalarFeasible
  omega

/-- Exact H0 side conditions, with the inherent nonnegative boundary count. -/
theorem feasible_at_zero_iff (s b : Int) (hb : 0 ≤ b) :
    scalarFeasible s b 0 ↔ s % 2 = 1 ∧ 3 ≤ s := by
  unfold scalarFeasible
  omega

/-- Exact H1 side conditions under positive shore capacity. -/
theorem feasible_at_one_iff (s b : Int) (hs : 1 ≤ s) :
    scalarFeasible s b 1 ↔ s % 2 = 0 ∧ 1 ≤ b := by
  unfold scalarFeasible
  omega

/-- Exact H2 feasibility when the shore capacity is one. -/
theorem feasible_at_two_when_capacity_one (b : Int) :
    scalarFeasible 1 b 2 ↔ 2 ≤ b := by
  unfold scalarFeasible
  omega

/-- The smallest feasible total belongs to exactly the three displayed
lower-endpoint cases (which are mutually exclusive under hs). -/
theorem lower_endpoint_cases {s b x : Int} (hs : 1 ≤ s)
    (hx : scalarFeasible s b x) :
    (s % 2 = 1 ∧ 3 ≤ s ∧ lowerEndpoint s = 0) ∨
    (s % 2 = 0 ∧ 1 ≤ b ∧ lowerEndpoint s = 1) ∨
    (s = 1 ∧ 2 ≤ b ∧ lowerEndpoint s = 2) := by
  unfold scalarFeasible at hx
  unfold lowerEndpoint
  split
  · omega
  · split <;> omega

/-- The greatest feasible total belongs to one of the two displayed
upper-endpoint cases with its exact side conditions. -/
theorem upper_endpoint_cases {s b x : Int}
    (hx : scalarFeasible s b x) :
    ((s + b) % 2 = 1 ∧ 3 ≤ s + b ∧ upperEndpoint s b = b) ∨
    ((s + b) % 2 = 0 ∧ 1 ≤ b ∧ 4 ≤ s + b ∧ upperEndpoint s b = b - 1) := by
  unfold scalarFeasible at hx
  unfold upperEndpoint
  split <;> omega

/-- Every nonempty scalar feasible set has a density maximizer at its
least or greatest parity-compatible total. This is a rational optimum
statement, not merely a polynomial identity. -/
theorem scalar_endpoint_maximum (s e b : Int) (hs : 1 ≤ s)
    (hne : ∃ x, scalarFeasible s b x) :
    ∃ z, scalarFeasible s b z ∧
      (z = lowerEndpoint s ∨ z = upperEndpoint s b) ∧
      ∀ x, scalarFeasible s b x → scalarDensity s e x ≤ scalarDensity s e z := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases hsign : e + 1 ≤ s
  · have hu := upper_endpoint_feasible hx₀
    refine ⟨upperEndpoint s b, hu, Or.inr rfl, ?_⟩
    intro x hx
    exact scalar_density_mono s e x (upperEndpoint s b)
      hx.2.2.2 hu.2.2.2 (le_upper_endpoint hx) hsign
  · have hl := lower_endpoint_feasible hs hx₀
    refine ⟨lowerEndpoint s, hl, Or.inl rfl, ?_⟩
    intro x hx
    exact scalar_density_antitone s e (lowerEndpoint s) x
      hl.2.2.2 hx.2.2.2 (lower_endpoint_le hx) (by omega)

/-- The L0 value after substituting the degree-count identity. -/
theorem density_at_boundary (s e b d : Int) (hd : d = 2 * e + b) :
    scalarDensity s e b = (d + b) /. (s + b - 1) := by
  unfold scalarDensity
  have hn : 2 * (e + b) = d + b := by omega
  rw [hn]

/-- The L1 value after substituting the degree-count identity. -/
theorem density_before_boundary (s e b d : Int) (hd : d = 2 * e + b) :
    scalarDensity s e (b - 1) = (d + b - 2) /. (s + b - 2) := by
  unfold scalarDensity
  have hn : 2 * (e + (b - 1)) = d + b - 2 := by omega
  have hh : s + (b - 1) - 1 = s + b - 2 := by omega
  rw [hn, hh]

/-- The H0 value after substituting the degree-count identity. -/
theorem density_at_zero (s e b d : Int) (hd : d = 2 * e + b) :
    scalarDensity s e 0 = (d - b) /. (s - 1) := by
  unfold scalarDensity
  have hn : 2 * (e + 0) = d - b := by omega
  rw [hn]
  simp

/-- The H1 value after substituting the degree-count identity. -/
theorem density_at_one (s e b d : Int) (hd : d = 2 * e + b) :
    scalarDensity s e 1 = (d - b + 2) /. s := by
  unfold scalarDensity
  have hn : 2 * (e + 1) = d - b + 2 := by omega
  have hh : s + 1 - 1 = s := by omega
  rw [hn, hh]

/-- The H2 scalar value, once the graph argument has supplied e = 0. -/
theorem density_h2_value : scalarDensity 1 0 2 = 2 := by
  decide

end Paper2
