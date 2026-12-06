import Paper2Math.GRRealSubmodular

/-! Exact real-valued parity minimization by the ordered-pair reduction.
The ordinary oracle contract contains only ordinary least minimization;
parity coverage and the number of calls are proved here.
-/
noncomputable section
namespace Paper2Math.GRReal
open Paper2 Paper2.GR

def OrdinaryOracleSpec {n : Nat} (C : Shore n → Prop) (f : Shore n → ℝ)
    (oracle : Fin n → Fin n → Option (Shore n)) : Prop :=
  ∀ a b, (oracle a b = none ↔ ¬ ∃ U, ForcedPair C a b U) ∧
    (∀ U, oracle a b = some U → LeastMinimizer (ForcedPair C a b) f U)

/-- Ordinary least-minimizer oracles exist for every real submodular lattice.
This is an existence result, not an efficient implementation by enumeration. -/
theorem ordinary_oracle_exists {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    (hC : Lattice C) (hf : Submodular C f) :
    ∃ oracle, OrdinaryOracleSpec C f oracle := by
  classical
  let oracle := fun a b => if h : ∃ U, ForcedPair C a b U then
    some (Classical.choose (forced_pair_least_minimizer_exists hC hf a b h)) else none
  refine ⟨oracle, ?_⟩
  intro a b
  by_cases h : ∃ U, ForcedPair C a b U
  · refine ⟨by simp [oracle, h], ?_⟩
    intro U hu
    simp only [oracle, dite_eq_left h, Option.some.injEq] at hu
    exact hu ▸ Classical.choose_spec (forced_pair_least_minimizer_exists hC hf a b h)
  · exact ⟨by simp [oracle, h], by intro U hu; simp [oracle, h] at hu⟩

/-- All retained ordinary solutions are feasible for the requested parity family. -/
theorem parity_candidates_sound {n : Nat} {C : Shore n → Prop} {f : Shore n → ℝ}
    {oracle : Fin n → Fin n → Option (Shore n)} (hspec : OrdinaryOracleSpec C f oracle)
    (P : Shore n → Bool) (q : Bool) (U : Shore n)
    (hU : U ∈ parityCandidates oracle P q) : C U ∧ P U = q := by
  obtain ⟨⟨a, b, hsolve⟩, hpU⟩ := (mem_parity_candidates oracle P q U).mp hU
  exact ⟨((hspec a b).2 U hsolve).1.1, hpU⟩

/--
The all-pairs ordinary-cut reduction contains a true parity optimum whenever
one exists. Its coverage follows from the separating-pair proof above.
-/
theorem parity_candidates_complete {n : Nat} {C : Shore n → Prop}
    {f : Shore n → ℝ} {P : Shore n → Bool} {oracle : Fin n → Fin n → Option (Shore n)}
    (hC : Lattice C) (hf : Submodular C f) (hp : ModularParity P)
    (hspec : OrdinaryOracleSpec C f oracle) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false))
    (hne : ∃ U, C U ∧ P U = q) :
    ∃ S ∈ parityCandidates oracle P q, ∀ X, C X → P X = q → f S ≤ f X := by
  obtain ⟨S, a, b, _, hpS, hleast, hmin⟩ :=
    parity_optimum_is_pair_minimum hC hf hp q hseparated hne
  cases ho : oracle a b with
  | none => exact False.elim (((hspec a b).1.mp ho) ⟨S, hleast.1⟩)
  | some W =>
    have he : S = W := least_minimizer_unique hleast ((hspec a b).2 W ho)
    subst W
    exact ⟨S, (mem_parity_candidates oracle P q S).mpr ⟨⟨a, b, ho⟩, hpS⟩, hmin⟩

/-- Executable real-valued argmin over the polynomial candidate list. -/
def realArgmin {α : Type} (f : α → ℝ) : List α → Option α
  | [] => none
  | a :: xs => match realArgmin f xs with
    | none => some a
    | some b => if f a ≤ f b then some a else some b

theorem real_argmin_none_iff {α : Type} (f : α → ℝ) (xs : List α) :
    realArgmin f xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [realArgmin]
  | cons a xs =>
    simp only [realArgmin]
    split
    · simp
    · split <;> simp

theorem real_argmin_mem {α : Type} (f : α → ℝ) (xs : List α)
    (a : α) (h : realArgmin f xs = some a) : a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [realArgmin] at h
  | cons b bs ih =>
    simp only [realArgmin] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · rename_i c hc
      split at h
      · cases h
        exact List.mem_cons_self
      · cases h
        exact List.mem_cons_of_mem b (ih _ hc)

theorem real_argmin_le {α : Type} (f : α → ℝ) (xs : List α)
    (a : α) (h : realArgmin f xs = some a) : ∀ x ∈ xs, f a ≤ f x := by
  induction xs generalizing a with
  | nil => simp [realArgmin] at h
  | cons b bs ih =>
    simp only [realArgmin] at h
    split at h
    · rename_i hn
      cases h
      have hbs : bs = [] := (real_argmin_none_iff f bs).mp hn
      subst bs
      simp
    · rename_i c hc
      split at h
      · rename_i hbc
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with hxb | hxs
        · subst x
          exact le_refl _
        · exact le_trans hbc (ih c hc x hxs)
      · rename_i hbc
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with hxb | hxs
        · subst x
          linarith
        · exact ih _ hc x hxs

/-- Full parity oracle: ordinary pair calls, parity filtering, and exact final selection. -/
def parityOracle {n : Nat} (f : Shore n → ℝ)
    (oracle : Fin n → Fin n → Option (Shore n)) (P : Shore n → Bool) (q : Bool) :
    Option (Shore n) := realArgmin f (parityCandidates oracle P q)

theorem parity_candidates_empty_iff {n : Nat} {C : Shore n → Prop}
    {f : Shore n → ℝ} {P : Shore n → Bool} {oracle : Fin n → Fin n → Option (Shore n)}
    (hC : Lattice C) (hf : Submodular C f) (hp : ModularParity P)
    (hspec : OrdinaryOracleSpec C f oracle) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false)) :
    parityCandidates oracle P q = [] ↔ ¬ ∃ U, C U ∧ P U = q := by
  constructor
  · intro he hne
    obtain ⟨S, hS, _⟩ := parity_candidates_complete hC hf hp hspec q hseparated hne
    simp [he] at hS
  · intro hn
    cases he : parityCandidates oracle P q with
    | nil => rfl
    | cons U us =>
      have hm : U ∈ parityCandidates oracle P q := by simp [he]
      exact False.elim (hn ⟨U, parity_candidates_sound hspec P q U hm⟩)

theorem parity_oracle_none_iff {n : Nat} {C : Shore n → Prop}
    {f : Shore n → ℝ} {P : Shore n → Bool} {oracle : Fin n → Fin n → Option (Shore n)}
    (hC : Lattice C) (hf : Submodular C f) (hp : ModularParity P)
    (hspec : OrdinaryOracleSpec C f oracle) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false)) :
    parityOracle f oracle P q = none ↔ ¬ ∃ U, C U ∧ P U = q := by
  rw [parityOracle, real_argmin_none_iff]
  exact parity_candidates_empty_iff hC hf hp hspec q hseparated

/-- Complete exact minimization correctness for the implemented parity reduction. -/
theorem parity_oracle_some_correct {n : Nat} {C : Shore n → Prop}
    {f : Shore n → ℝ} {P : Shore n → Bool} {oracle : Fin n → Fin n → Option (Shore n)}
    (hC : Lattice C) (hf : Submodular C f) (hp : ModularParity P)
    (hspec : OrdinaryOracleSpec C f oracle) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false))
    (S : Shore n) (hsolve : parityOracle f oracle P q = some S) :
    C S ∧ P S = q ∧ ∀ X, C X → P X = q → f S ≤ f X := by
  have hmem := real_argmin_mem f (parityCandidates oracle P q) S hsolve
  have hfeas := parity_candidates_sound hspec P q S hmem
  obtain ⟨W, hW, hbest⟩ := parity_candidates_complete hC hf hp hspec q hseparated ⟨S, hfeas⟩
  refine ⟨hfeas.1, hfeas.2, ?_⟩
  intro X hX hpX
  exact le_trans (real_argmin_le f (parityCandidates oracle P q) S hsolve W hW)
    (hbest X hX hpX)


/-- Each query returns an ordinary answer and the number of ordinary cut calls.
Infeasible forced memberships require zero calls; a feasible contraction uses one. -/
def collectCountedPairs {n : Nat}
    (oracle : Fin n → Fin n → Option (Shore n) × Nat) :
    List (Fin n × Fin n) → List (Shore n) × Nat
  | [] => ([], 0)
  | p :: ps =>
    let answer := oracle p.1 p.2
    let tail := collectCountedPairs oracle ps
    (match answer.1 with | none => tail.1 | some U => U :: tail.1,
      answer.2 + tail.2)

theorem collect_counted_pair_values {n : Nat}
    (oracle : Fin n → Fin n → Option (Shore n) × Nat)
    (ps : List (Fin n × Fin n)) :
    (collectCountedPairs oracle ps).1 = ps.filterMap (fun p => (oracle p.1 p.2).1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [collectCountedPairs, List.filterMap_cons]
    cases ho : (oracle p.1 p.2).1 <;> simp [ih]

theorem collect_counted_pair_calls_le {n : Nat}
    (oracle : Fin n → Fin n → Option (Shore n) × Nat)
    (hcost : ∀ a b, (oracle a b).2 ≤ 1) (ps : List (Fin n × Fin n)) :
    (collectCountedPairs oracle ps).2 ≤ ps.length := by
  induction ps with
  | nil => simp [collectCountedPairs]
  | cons p ps ih =>
    have hc := hcost p.1 p.2
    change (oracle p.1 p.2).2 + (collectCountedPairs oracle ps).2 ≤ ps.length + 1
    omega

/-- The reduction calls the supplied ordinary oracle once on each ordered pair,
then scans the parity-feasible returned shores using exact real comparisons. -/
def countedParityOracle {n : Nat} (f : Shore n → ℝ)
    (oracle : Fin n → Fin n → Option (Shore n) × Nat)
    (P : Shore n → Bool) (q : Bool) : Option (Shore n) × Nat :=
  let calls := collectCountedPairs oracle (orderedPairs n)
  (realArgmin f (calls.1.filter (fun U => P U == q)), calls.2)

theorem counted_parity_oracle_value {n : Nat} (f : Shore n → ℝ)
    (oracle : Fin n → Fin n → Option (Shore n) × Nat)
    (P : Shore n → Bool) (q : Bool) :
    (countedParityOracle f oracle P q).1 =
      parityOracle f (fun a b => (oracle a b).1) P q := by
  simp only [countedParityOracle, collect_counted_pair_values,
    parityOracle, parityCandidates, pairCandidates]

theorem counted_parity_oracle_calls {n : Nat} (f : Shore n → ℝ)
    (oracle : Fin n → Fin n → Option (Shore n) × Nat)
    (hcost : ∀ a b, (oracle a b).2 ≤ 1) (P : Shore n → Bool) (q : Bool) :
    (countedParityOracle f oracle P q).2 ≤ n * n := by
  change (collectCountedPairs oracle (orderedPairs n)).2 ≤ n * n
  rw [← ordered_pairs_length]
  exact collect_counted_pair_calls_le oracle hcost _

/-- Full finite-lattice theorem: no parity coverage hypothesis is supplied. -/
theorem real_parity_oracle_reduction {n : Nat} {C : Shore n → Prop}
    {f : Shore n → ℝ} {P : Shore n → Bool}
    (hC : Lattice C) (hf : Submodular C f) (hp : ModularParity P)
    (oracle : Fin n → Fin n → Option (Shore n) × Nat)
    (hspec : OrdinaryOracleSpec C f (fun a b => (oracle a b).1))
    (hcost : ∀ a b, (oracle a b).2 ≤ 1) (q : Bool)
    (hseparated : ∀ U, C U → (∃ a, U a = true) ∧ (∃ b, U b = false)) :
    (countedParityOracle f oracle P q).2 ≤ n * n ∧
    ((countedParityOracle f oracle P q).1 = none ↔ ¬ ∃ U, C U ∧ P U = q) ∧
    (∀ S, (countedParityOracle f oracle P q).1 = some S →
      C S ∧ P S = q ∧ ∀ X, C X → P X = q → f S ≤ f X) := by
  refine ⟨counted_parity_oracle_calls f oracle hcost P q, ?_, ?_⟩
  · rw [counted_parity_oracle_value]
    exact parity_oracle_none_iff hC hf hp hspec q hseparated
  · intro S hS
    rw [counted_parity_oracle_value] at hS
    exact parity_oracle_some_correct hC hf hp hspec q hseparated S hS

end Paper2Math.GRReal
