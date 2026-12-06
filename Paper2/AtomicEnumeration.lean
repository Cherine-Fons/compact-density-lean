import Paper2.AtomicDomains

/-!
An executable list of atomic descriptors for every branch. Its precise family
counts use canonical three-element sublists, not ordered triples.
-/

namespace Paper2

/-- Polynomially many atomic descriptors, including harmless conflicting ones. -/
def branchAtoms {n : Nat} (G : CompactInstance n) : DensityBranch → List (AtomicDescriptor n)
  | .low0 => [⟨plusTerminals G, true, [], []⟩]
  | .low1 => (surplusVertices G).flatMap fun p => G.support.flatMap fun e =>
      [⟨plusTerminals G, false, [p,e.u], [e.v]⟩,
       ⟨plusTerminals G, false, [p,e.v], [e.u]⟩]
  | .high0 =>
      (largeCapacityVertices G).map (fun a => ⟨capacityTerminals G, true, [a], []⟩) ++
      (chooseSublists 3 (unitCapacityVertices G)).map
        (fun I => ⟨capacityTerminals G, true, I, []⟩)
  | .high1 => G.support.flatMap fun e =>
      [⟨capacityTerminals G, false, [e.u], [e.v]⟩,
       ⟨capacityTerminals G, false, [e.v], [e.u]⟩]

private theorem exists_mem_flatMap_atomic {α β : Type} (xs : List α)
    (f : α → List β) (P : β → Prop) :
    (∃ b ∈ xs.flatMap f, P b) ↔ ∃ a ∈ xs, ∃ b ∈ f a, P b := by
  constructor
  · rintro ⟨b, hb, hP⟩
    obtain ⟨a, ha, hab⟩ := List.mem_flatMap.mp hb
    exact ⟨a, ha, b, hab, hP⟩
  · rintro ⟨a, ha, b, hab, hP⟩
    exact ⟨b, List.mem_flatMap.mpr ⟨a, ha, hab⟩, hP⟩

private theorem exists_mem_map_atomic {α β : Type} (xs : List α)
    (f : α → β) (P : β → Prop) :
    (∃ b ∈ xs.map f, P b) ↔ ∃ a ∈ xs, P (f a) := by
  constructor
  · rintro ⟨b, hb, hP⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, ha, hP⟩
  · rintro ⟨a, ha, hP⟩
    exact ⟨f a, List.mem_map.mpr ⟨a, ha, rfl⟩, hP⟩

private theorem exists_mem_append_atomic {α : Type} (xs ys : List α) (P : α → Prop) :
    (∃ a ∈ xs ++ ys, P a) ↔ (∃ a ∈ xs, P a) ∨ ∃ a ∈ ys, P a := by
  simp only [List.mem_append, or_and_right, exists_or]

private theorem exists_mem_pair_atomic {α : Type} (a b : α) (P : α → Prop) :
    (∃ x ∈ [a,b], P x) ↔ P a ∨ P b := by
  simp [or_and_right, exists_or]

/-- Exact union equality between a branch and its enumerated atomic families. -/
theorem branch_atomic_union {n : Nat} (G : CompactInstance n) (ha : Active G)
    (j : DensityBranch) (U : Shore n) :
    BranchDomain G j U ↔ ∃ F ∈ branchAtoms G j, F.Accepts U := by
  cases j with
  | low0 =>
    simpa [branchAtoms, AtomicDescriptor.Accepts] using low0_atomic_decomposition G U
  | low1 =>
    simp only [branchAtoms, exists_mem_flatMap_atomic, exists_mem_pair_atomic,
      AtomicDescriptor.Accepts]
    exact low1_atomic_decomposition G ha U
  | high0 =>
    simp only [branchAtoms, exists_mem_append_atomic, exists_mem_map_atomic,
      AtomicDescriptor.Accepts]
    exact high0_atomic_decomposition G U
  | high1 =>
    simp only [branchAtoms, exists_mem_flatMap_atomic, exists_mem_pair_atomic,
      AtomicDescriptor.Accepts]
    exact high1_atomic_decomposition G U

private theorem length_flatMap_constant_atomic {α β : Type} (xs : List α)
    (f : α → List β) (c : Nat) (h : ∀ x ∈ xs, (f x).length = c) :
    (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [hx, ht, Nat.add_mul, Nat.add_comm]

theorem surplus_vertices_length_le {n : Nat} (G : CompactInstance n) :
    (surplusVertices G).length ≤ n := by
  have h := List.length_filter_le (fun v => decide (G.capacity v < vertexDegree G.support v))
    (List.finRange n)
  simpa [surplusVertices] using h

theorem large_capacity_vertices_length_le {n : Nat} (G : CompactInstance n) :
    (largeCapacityVertices G).length ≤ n := by
  have h := List.length_filter_le (fun v => decide (2 ≤ G.capacity v)) (List.finRange n)
  simpa [largeCapacityVertices] using h

theorem unit_capacity_vertices_length_le {n : Nat} (G : CompactInstance n) :
    (unitCapacityVertices G).length ≤ n := by
  have h := List.length_filter_le (fun v => decide (G.capacity v = 1)) (List.finRange n)
  simpa [unitCapacityVertices] using h

theorem low0_atomic_count {n : Nat} (G : CompactInstance n) :
    (branchAtoms G .low0).length = 1 := rfl

theorem low1_atomic_count_exact {n : Nat} (G : CompactInstance n) :
    (branchAtoms G .low1).length = (surplusVertices G).length * (2 * G.support.length) := by
  apply length_flatMap_constant_atomic
  intro p _
  rw [length_flatMap_constant_atomic G.support _ 2 (by intro e _; rfl)]
  omega

theorem low1_atomic_count_le {n : Nat} (G : CompactInstance n) :
    (branchAtoms G .low1).length ≤ 2 * G.support.length * n := by
  rw [low1_atomic_count_exact]
  have h := Nat.mul_le_mul_right (2 * G.support.length) (surplus_vertices_length_le G)
  simpa [Nat.mul_comm] using h

theorem high0_atomic_count_exact {n : Nat} (G : CompactInstance n) :
    (branchAtoms G .high0).length = (largeCapacityVertices G).length +
      binomial (unitCapacityVertices G).length 3 := by
  simp [branchAtoms, length_choose_sublists]

theorem high0_atomic_count_le {n : Nat} (G : CompactInstance n) :
    (branchAtoms G .high0).length ≤ n + binomial n 3 := by
  rw [high0_atomic_count_exact]
  have h1 := large_capacity_vertices_length_le G
  have h2 := binomial_mono (unit_capacity_vertices_length_le G) 3
  omega

theorem high1_atomic_count {n : Nat} (G : CompactInstance n) :
    (branchAtoms G .high1).length = 2 * G.support.length := by
  rw [branchAtoms, length_flatMap_constant_atomic G.support _ 2 (by intro e _; rfl)]
  omega

/-- The exact support-dimensional family carrier from the manuscript. -/
theorem total_atomic_count_le {n : Nat} (G : CompactInstance n) :
    (branchAtoms G .low0).length + (branchAtoms G .low1).length +
      (branchAtoms G .high0).length + (branchAtoms G .high1).length ≤
        1 + 2 * G.support.length * n + n + binomial n 3 + 2 * G.support.length := by
  have h0 := low0_atomic_count G
  have h1 := low1_atomic_count_le G
  have h2 := high0_atomic_count_le G
  have h3 := high1_atomic_count G
  omega

/-- Atomic nonemptiness and branch nonemptiness agree through the exact union. -/
theorem branch_nonempty_iff_atomic_nonempty {n : Nat} (G : CompactInstance n)
    (ha : Active G) (j : DensityBranch) :
    (∃ U, BranchDomain G j U) ↔ ∃ F ∈ branchAtoms G j, ∃ U, F.Accepts U := by
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨F, hF, hFU⟩ := (branch_atomic_union G ha j U).mp hU
    exact ⟨F, hF, U, hFU⟩
  · rintro ⟨F, hF, U, hFU⟩
    exact ⟨U, (branch_atomic_union G ha j U).mpr ⟨F, hF, hFU⟩⟩

/-- An explicit polynomial carrier; the exact binomial bound remains available. -/
theorem total_atomic_count_polynomial {n : Nat} (G : CompactInstance n) :
    (branchAtoms G .low0).length + (branchAtoms G .low1).length +
      (branchAtoms G .high0).length + (branchAtoms G .high1).length ≤
        1 + 2 * G.support.length * n + n + n * n * n + 2 * G.support.length := by
  have h := total_atomic_count_le G
  have hc := binomial_three_le_cube n
  omega

end Paper2
