import Paper2.GlobalDensity
import Paper2.OutputContract

/-!
Composition of the proved mathematical maximum with the exact output contract.

`semanticDensityResult` is a noncomputable reference specification. It uses the
finite semantic maximum, not the paper's strongly polynomial solver. Its proofs
establish that a correct exact result exists with an unreduced integer value and
the required emptiness convention. They assert no executable operation count.
-/

namespace Paper2

/-- A reference result selected from the proved global maximum. -/
noncomputable def semanticDensityResult {n : Nat} (G : CompactInstance n) :
    DensityResult G :=
  match h : globalBestPair G with
  | none => .empty
  | some p => resultFromAdmissible G p.1 p.2 (globalBestPair_admissible G p h)

/-- The reference result reports true emptiness or supplies a global maximizer. -/
theorem semantic_result_correct {n : Nat} (G : CompactInstance n) :
    DensityResultCorrect (semanticDensityResult G) := by
  unfold semanticDensityResult
  split
  · rename_i hn
    change ∀ U ys, ¬ CompactAdmissible G U ys
    intro U ys hy
    exact (globalBestPair_none_iff G).mp hn ⟨U, ys, hy⟩
  · rename_i p hp
    rw [result_from_admissible_correct_iff]
    intro U ys hy
    have hle := globalDensity_dominates G U ys hy
    simpa [globalDensity, hp, pairScore] using hle

/-- In both cases the stored integer pair represents the specified global density. -/
theorem semantic_result_value {n : Nat} (G : CompactInstance n) :
    densityFractionValue (densityResultFraction (semanticDensityResult G)) =
      globalDensity G := by
  unfold semanticDensityResult
  split
  · rename_i hn
    simp [densityResultFraction, zero_density_fraction_value, globalDensity, hn]
  · rename_i p hp
    simp [resultFromAdmissible, densityResultFraction,
      fraction_from_admissible_value, globalDensity, hp, pairScore]

/-- The reference result's flag is equivalent to actual family emptiness. -/
theorem semantic_result_reports_empty_iff {n : Nat} (G : CompactInstance n) :
    densityResultReportsEmpty (semanticDensityResult G) = true ↔
      ¬ ∃ U ys, CompactAdmissible G U ys := by
  unfold semanticDensityResult
  split
  · rename_i hn
    exact ⟨fun _ => (globalBestPair_none_iff G).mp hn, fun _ => rfl⟩
  · rename_i p hp
    have had := globalBestPair_admissible G p hp
    constructor
    · intro hf
      simp [resultFromAdmissible, densityResultReportsEmpty] at hf
    · intro hnone
      exact False.elim (hnone ⟨p.1, p.2, had⟩)

/-- An empty family produces exactly (0,1), a true flag, and no witness. -/
theorem semantic_result_of_empty {n : Nat} (G : CompactInstance n)
    (hempty : ¬ ∃ U ys, CompactAdmissible G U ys) :
    (densityResultFraction (semanticDensityResult G)).numerator = 0 ∧
    (densityResultFraction (semanticDensityResult G)).denominator = 1 ∧
    densityResultReportsEmpty (semanticDensityResult G) = true ∧
    densityResultWitness (semanticDensityResult G) = none := by
  have hr : semanticDensityResult G = DensityResult.empty := by
    unfold semanticDensityResult
    split
    · rfl
    · rename_i p hp
      exact False.elim (hempty ⟨p.1, p.2, globalBestPair_admissible G p hp⟩)
  rw [hr]
  exact density_result_empty_output G

/-- A nonempty family produces an admissible witness attaining the global value. -/
theorem semantic_result_attains {n : Nat} (G : CompactInstance n)
    (hne : ∃ U ys, CompactAdmissible G U ys) :
    ∃ U ys, densityResultWitness (semanticDensityResult G) = some (U, ys) ∧
      CompactAdmissible G U ys ∧ compactPairDensity G U ys = globalDensity G := by
  have hf : densityResultReportsEmpty (semanticDensityResult G) = false := by
    cases hflag : densityResultReportsEmpty (semanticDensityResult G) with
    | false => rfl
    | true => exact False.elim ((semantic_result_reports_empty_iff G).mp hflag hne)
  obtain ⟨U, ys, hw, hy, hv⟩ :=
    density_result_nonempty_has_witness (semanticDensityResult G) hf
  exact ⟨U, ys, hw, hy, hv.symm.trans (semantic_result_value G)⟩

/-- A correct exact output exists without any coprimality requirement. -/
theorem exact_density_output_exists {n : Nat} (G : CompactInstance n) :
    ∃ result : DensityResult G, DensityResultCorrect result ∧
      densityFractionValue (densityResultFraction result) = globalDensity G := by
  exact ⟨semanticDensityResult G, semantic_result_correct G, semantic_result_value G⟩

end Paper2
