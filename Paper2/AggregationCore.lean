import Paper2.CompactGraph
import Init.Data.List.Sort.Lemmas

/-!
Constructive normalization of a loopless list of raw, possibly repeated,
unordered support records. Endpoints are oriented, records are merge-sorted,
and adjacent equal endpoint classes are summed. No edge copies are expanded.
-/

namespace Paper2.Aggregation

structure RawEdge (n : Nat) where
  u : Fin n
  v : Fin n
  loopless : u ≠ v
  multiplicity : Nat
  multiplicity_pos : 0 < multiplicity

def orient {n : Nat} (e : RawEdge n) : SupportEdge n :=
  if h : e.u.val < e.v.val then
    ⟨e.u, e.v, h, e.multiplicity, e.multiplicity_pos⟩
  else
    ⟨e.v, e.u, by
      have hn : e.u.val ≠ e.v.val := fun he => e.loopless (Fin.ext he)
      omega, e.multiplicity, e.multiplicity_pos⟩

def ends {n : Nat} (e : SupportEdge n) : Fin n × Fin n := (e.u, e.v)

def endpointLE {n : Nat} (e f : SupportEdge n) : Prop :=
  e.u.val < f.u.val ∨ (e.u = f.u ∧ e.v.val ≤ f.v.val)

instance {n : Nat} (e f : SupportEdge n) : Decidable (endpointLE e f) :=
  inferInstanceAs (Decidable (_ ∨ _))

def endpointLEB {n : Nat} (e f : SupportEdge n) : Bool := decide (endpointLE e f)

def addParallel {n : Nat} (e f : SupportEdge n) : SupportEdge n :=
  ⟨e.u, e.v, e.oriented, e.multiplicity + f.multiplicity,
    by have := e.multiplicity_pos; omega⟩

def prependMerged {n : Nat} (e : SupportEdge n) : List (SupportEdge n) → List (SupportEdge n)
  | [] => [e]
  | f :: fs => if ends e = ends f then addParallel e f :: fs else e :: f :: fs

def coalesce {n : Nat} : List (SupportEdge n) → List (SupportEdge n)
  | [] => []
  | e :: es => prependMerged e (coalesce es)

def aggregate {n : Nat} (es : List (RawEdge n)) : List (SupportEdge n) :=
  coalesce ((es.map orient).mergeSort endpointLEB)

def weightedSum {n : Nat} (w : Fin n → Fin n → Nat)
    (es : List (SupportEdge n)) : Nat :=
  (es.map fun e => w e.u e.v * e.multiplicity).sum

theorem endpoint_le_trans {n : Nat} (e f g : SupportEdge n)
    (hef : endpointLE e f) (hfg : endpointLE f g) : endpointLE e g := by
  unfold endpointLE at *
  rcases hef with h | ⟨h, hv⟩
  · left; rcases hfg with hfg | ⟨he, _⟩ <;> (try subst he) <;> omega
  · rcases hfg with hfg | ⟨he, hgv⟩
    · left; have := congrArg Fin.val h; omega
    · right; exact ⟨h.trans he, by omega⟩

theorem endpoint_le_total {n : Nat} (e f : SupportEdge n) :
    endpointLE e f ∨ endpointLE f e := by
  by_cases h : e.u.val < f.u.val
  · exact Or.inl (Or.inl h)
  · by_cases h' : f.u.val < e.u.val
    · exact Or.inr (Or.inl h')
    · have he : e.u = f.u := Fin.ext (by omega)
      by_cases hv : e.v.val ≤ f.v.val
      · exact Or.inl (Or.inr ⟨he, hv⟩)
      · exact Or.inr (Or.inr ⟨he.symm, by omega⟩)

theorem endpoint_le_antisymm {n : Nat} (e f : SupportEdge n)
    (hef : endpointLE e f) (hfe : endpointLE f e) : ends e = ends f := by
  unfold endpointLE at *
  have hu : e.u = f.u := by
    apply Fin.ext
    rcases hef with h | ⟨h, _⟩ <;> rcases hfe with h' | ⟨h', _⟩ <;>
      (try have := congrArg Fin.val h) <;> (try have := congrArg Fin.val h') <;> omega
  have hv : e.v = f.v := by
    apply Fin.ext
    have := congrArg Fin.val hu
    rcases hef with h | ⟨_, h⟩ <;> rcases hfe with h' | ⟨_, h'⟩ <;> omega
  simp [ends, hu, hv]

theorem sort_sorted {n : Nat} (es : List (SupportEdge n)) :
    (es.mergeSort endpointLEB).Pairwise endpointLE := by
  have hh := List.pairwise_mergeSort (le := endpointLEB)
    (fun a b c hab hbc => by
      simp only [endpointLEB, decide_eq_true_eq] at *
      exact endpoint_le_trans a b c hab hbc)
    (fun a b => by
      rcases endpoint_le_total a b with h | h <;> simp [endpointLEB, h]) es
  exact hh.imp (fun h => by simpa only [endpointLEB, decide_eq_true_eq] using h)

theorem prepend_weighted_sum {n : Nat} (w : Fin n → Fin n → Nat)
    (e : SupportEdge n) (es : List (SupportEdge n)) :
    weightedSum w (prependMerged e es) = w e.u e.v * e.multiplicity + weightedSum w es := by
  cases es with
  | nil => simp [prependMerged, weightedSum]
  | cons f fs =>
    by_cases h : ends e = ends f
    · have hu : e.u = f.u := congrArg Prod.fst h
      have hv : e.v = f.v := congrArg Prod.snd h
      simp [prependMerged, h, weightedSum, addParallel, hu, hv, Nat.mul_add,
        Nat.add_assoc]
    · simp [prependMerged, h, weightedSum]

theorem coalesce_weighted_sum {n : Nat} (w : Fin n → Fin n → Nat)
    (es : List (SupportEdge n)) : weightedSum w (coalesce es) = weightedSum w es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change weightedSum w (prependMerged e (coalesce es)) = _
    rw [prepend_weighted_sum, ih]
    rfl

theorem aggregate_weighted_sum {n : Nat} (w : Fin n → Fin n → Nat)
    (es : List (RawEdge n)) : weightedSum w (aggregate es) = weightedSum w (es.map orient) := by
  rw [aggregate, coalesce_weighted_sum]
  exact ((List.mergeSort_perm (es.map orient) endpointLEB).map
    (fun (e : SupportEdge n) => w e.u e.v * e.multiplicity)).sum_nat

/-- In particular, the total multiplicity of each canonical unordered endpoint
class is exactly the sum of all raw records in that class. -/
theorem aggregate_parallel_class_sum {n : Nat} (es : List (RawEdge n))
    (u v : Fin n) :
    ((aggregate es).map fun e => if e.u = u ∧ e.v = v then e.multiplicity else 0).sum =
      (es.map fun e => if (orient e).u = u ∧ (orient e).v = v
        then e.multiplicity else 0).sum := by
  have hh := aggregate_weighted_sum (fun a b => if a = u ∧ b = v then 1 else 0) es
  unfold weightedSum at hh
  simp only [List.map_map] at hh
  have heq (e : SupportEdge n) :
      (if e.u = u ∧ e.v = v then 1 else 0) * e.multiplicity =
        (if e.u = u ∧ e.v = v then e.multiplicity else 0) := by
    split <;> simp
  have hraw (e : RawEdge n) : (orient e).multiplicity = e.multiplicity := by
    unfold orient; split <;> rfl
  simpa only [heq, Function.comp_def, hraw] using hh

theorem coalesce_key_origin {n : Nat} (es : List (SupportEdge n))
    (e : SupportEdge n) (he : e ∈ coalesce es) :
    ∃ f ∈ es, ends e = ends f := by
  induction es with
  | nil => simp [coalesce] at he
  | cons f fs ih =>
    simp only [coalesce] at he
    cases hc : coalesce fs with
    | nil =>
      simp [hc, prependMerged] at he
      subst e
      exact ⟨f, by simp, rfl⟩
    | cons g gs =>
      simp only [hc, prependMerged] at he
      split at he
      · simp only [List.mem_cons] at he
        rcases he with h | h
        · subst e; exact ⟨f, by simp, rfl⟩
        · obtain ⟨k, hk, hek⟩ := ih (by rw [hc]; simp [h])
          exact ⟨k, by simp [hk], hek⟩
      · simp only [List.mem_cons] at he
        rcases he with h | h
        · subst e; exact ⟨f, by simp, rfl⟩
        · obtain ⟨k, hk, hek⟩ := ih (by rw [hc]; exact List.mem_cons.mpr h)
          exact ⟨k, by simp [hk], hek⟩

theorem coalesce_strict_sorted {n : Nat} (es : List (SupportEdge n))
    (hs : es.Pairwise endpointLE) :
    (coalesce es).Pairwise (fun e f => endpointLE e f ∧ ends e ≠ ends f) := by
  induction es with
  | nil => simp [coalesce]
  | cons e es ih =>
    have hs' := (List.pairwise_cons.mp hs).2
    have hbefore := (List.pairwise_cons.mp hs).1
    have hi := ih hs'
    have hbefore' : ∀ f ∈ coalesce es, endpointLE e f := by
      intro f hf
      obtain ⟨g, hg, he⟩ := coalesce_key_origin es f hf
      have hu : f.u = g.u := congrArg Prod.fst he
      have hv : f.v = g.v := congrArg Prod.snd he
      have hh := hbefore g hg
      unfold endpointLE at *
      simpa only [hu, hv] using hh
    cases hc : coalesce es with
    | nil => simp [coalesce, hc, prependMerged]
    | cons f fs =>
      rw [hc] at hi hbefore'
      simp only [coalesce, hc, prependMerged]
      split
      · rename_i he
        apply List.pairwise_cons.mpr
        refine ⟨?_, (List.pairwise_cons.mp hi).2⟩
        intro g hg
        have hh := (List.pairwise_cons.mp hi).1 g hg
        have hu : e.u = f.u := congrArg Prod.fst he
        have hv : e.v = f.v := congrArg Prod.snd he
        simpa [endpointLE, ends, addParallel, hu, hv] using hh
      · rename_i hne
        apply List.pairwise_cons.mpr
        refine ⟨?_, hi⟩
        intro g hg
        refine ⟨hbefore' g hg, ?_⟩
        intro he
        rcases List.mem_cons.mp hg with hgf | hgf
        · subst g; exact hne he
        · have hfg := ((List.pairwise_cons.mp hi).1 g hgf).1
          have hu : e.u = g.u := congrArg Prod.fst he
          have hv : e.v = g.v := congrArg Prod.snd he
          have hfe : endpointLE f e := by
            unfold endpointLE at *; simpa only [hu, hv] using hfg
          exact hne (endpoint_le_antisymm e f (hbefore' f (by simp)) hfe)

theorem aggregate_simple {n : Nat} (es : List (RawEdge n)) :
    ((aggregate es).map ends).Nodup := by
  have hh := coalesce_strict_sorted _ (sort_sorted (es.map orient))
  apply List.pairwise_map.mpr
  exact hh.imp (fun h => h.2)

theorem coalesce_eq_nil_iff {n : Nat} (es : List (SupportEdge n)) :
    coalesce es = [] ↔ es = [] := by
  cases es with
  | nil => simp [coalesce]
  | cons e es =>
    cases hc : coalesce es with
    | nil => simp [coalesce, hc, prependMerged]
    | cons f fs => simp [coalesce, hc, prependMerged]; split <;> simp

theorem aggregate_nonempty {n : Nat} (es : List (RawEdge n)) (hne : es ≠ []) :
    aggregate es ≠ [] := by
  intro h
  have hh := (coalesce_eq_nil_iff _).mp h
  have hl := congrArg List.length hh
  simp at hl
  apply hne
  cases es <;> simp_all

end Paper2.Aggregation
