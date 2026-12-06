import Paper2.RationalRowBasis
import Paper2.GeometricPolyhedron

/-! Index a square full-rank subsystem of tight integer constraints.
The subsystem is selected from actual input constraints, preserving all
coefficient and right-hand-side bounds. -/
namespace Paper2
namespace RationalFace

/-- Extract a square system from the proved trivial tight-row kernel. -/
theorem square_tight_subsystem {n : Nat} (C : List (Inequality n)) (x : Point n)
    (hkernel : ∀ v : Point n, (∀ r ∈ C, Tight r x → value r v = 0) → v = (fun _ => 0)) :
    ∃ system : Fin n → Inequality n,
      (∀ j, system j ∈ C ∧ Tight (system j) x) ∧
      RationalBasis.JointKernelTrivial
        (fun j i => ((system j).coefficient i : Rat)) (List.finRange n) := by
  let tights := C.filter (fun r => decide (Tight r x))
  have hfull : RationalBasis.JointKernelTrivial
      (fun r : Inequality n => fun i => (r.coefficient i : Rat)) tights := by
    intro v hv
    apply hkernel
    intro r hr ht
    exact hv r (List.mem_filter.mpr ⟨hr, decide_eq_true ht⟩)
  obtain ⟨selected, hlen, hmem, hselected⟩ := RationalBasis.full_rank_subsystem_exists
    (fun r : Inequality n => fun i => (r.coefficient i : Rat)) tights hfull
  let system : Fin n → Inequality n := fun j => selected.get ⟨j.val, by omega⟩
  refine ⟨system, ?_, ?_⟩
  · intro j
    have hr := hmem (system j) (List.get_mem selected ⟨j.val, by omega⟩)
    simpa [tights] using hr
  · intro v hv
    apply hselected
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    let j : Fin n := ⟨i.val, by omega⟩
    have he : system j = r := by simpa [system, j] using hi
    have hh := hv j (by simp)
    change RationalBasis.dot (fun i => ((system j).coefficient i : Rat)) v = 0 at hh
    rw [he] at hh
    exact hh

/-- The geometric system has a square full-rank tight subsystem with bounded integer data. -/
theorem geometric_square_system_exists {n : Nat} (rows : List (Fin n → Int))
    (hne : rows ≠ []) (hrows : ∀ a ∈ rows, ∀ i, (a i).natAbs ≤ 1)
    (x : Point n) (hx : ∀ i, 0 ≤ x i) (hc : DKNV.GeometricChain (rowValues x rows))
    (hl : DKNV.lastValue (rowValues x rows) = 1) :
    ∃ y : Point n, ∃ system : Fin n → Inequality n,
      (∀ i, 0 ≤ y i) ∧ DKNV.GeometricChain (rowValues y rows) ∧
      DKNV.lastValue (rowValues y rows) = 1 ∧
      (∀ j, Tight (system j) y ∧ (system j).rhs.natAbs ≤ 1 ∧
        ∀ i, ((system j).coefficient i).natAbs ≤ 3) ∧
      RationalBasis.JointKernelTrivial
        (fun j i => ((system j).coefficient i : Rat)) (List.finRange n) := by
  obtain ⟨y, hy, hcy, hly, hkernel⟩ := normalized_geometric_full_rank_point rows hne x hx hc hl
  obtain ⟨system, hs, hks⟩ := square_tight_subsystem (geometricConstraints rows) y hkernel
  refine ⟨y, system, hy, hcy, hly, ?_, hks⟩
  intro j
  have hb := geometric_constraint_bounds rows hne hrows (system j) (hs j).1
  exact ⟨(hs j).2, hb.1, hb.2⟩

end RationalFace
end Paper2
