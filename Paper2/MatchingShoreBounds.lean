import Paper2.FractionalCoverBounds

/-!
Actual-copy incidence double counting for f-matchings. Every internal copy is
included in the pair's edge set; only crossing copies have selection bits.
-/
namespace Paper2

private theorem sum_zero_shore {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using ih

private theorem sum_add_shore {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x+g x)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_mul_shore {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    (xs.map (fun x => a*f x)).sum = a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem sum_le_shore {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem sum_indicator_shore {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map (fun x => if p x then (1 : Nat) else 0)).sum = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp,ih,Nat.add_comm]

private theorem sum_exchange_shore {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp [sum_zero_shore]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [sum_add_shore]

private theorem sum_eq_indicator_shore {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (a : α) :
    (xs.map (fun w => if a=w then (1 : Nat) else 0)).sum = if a∈xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hnd
    by_cases hax : a=x
    · subst a; simp [ih hn.2,hn.1]
    · simp [hax,ih hn.2]

def copyShoreIncidence {n : Nat} (es : List (SupportEdge n)) (U : Shore n)
    (c : GraphCopy es) : Nat :=
  (if U (unitCopyRecord es c).u then 1 else 0) +
    (if U (unitCopyRecord es c).v then 1 else 0)

private theorem copy_incidence_on_shore {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (c : GraphCopy es) :
    ((selectedVertices U).map (fun v => if copyIncident es v c then (1 : Nat) else 0)).sum =
      copyShoreIncidence es U c := by
  have hnd : (selectedVertices U).Nodup := List.Pairwise.filter U (List.nodup_finRange n)
  have hf (v : Fin n) : (if copyIncident es v c then (1 : Nat) else 0) =
      (if (unitCopyRecord es c).u=v then 1 else 0) +
      (if (unitCopyRecord es c).v=v then 1 else 0) := by
    have hne := supportEdge_ne (unitCopyRecord es c)
    by_cases hu : (unitCopyRecord es c).u=v <;>
      by_cases hv : (unitCopyRecord es c).v=v <;> simp [copyIncident,hu,hv] at *
  rw [funext hf,sum_add_shore,
    sum_eq_indicator_shore _ hnd (unitCopyRecord es c).u,
    sum_eq_indicator_shore _ hnd (unitCopyRecord es c).v]
  simp only [mem_selectedVertices]
  rfl

/-- Sum of degrees of a selected copy set over the shore, counted edgewise. -/
theorem selected_copy_shore_degree {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (M : GraphCopySelection es) :
    ((selectedVertices U).map (selectedCopyDegree es M)).sum =
      ((allUnitCopies (es.map SupportEdge.multiplicity)).map
        (fun c => if M c then copyShoreIncidence es U c else 0)).sum := by
  have hf (v : Fin n) : selectedCopyDegree es M v =
      ((allUnitCopies (es.map SupportEdge.multiplicity)).map
        (fun c => if M c && copyIncident es v c then (1 : Nat) else 0)).sum := by
    rw [sum_indicator_shore]
    rfl
  rw [funext hf,sum_exchange_shore]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  cases hm : M c
  · simp [sum_zero_shore]
  · simp only [Bool.true_and,ite_true]
    exact copy_incidence_on_shore es U c

/-- The witness edge set E(U) union F inside the actual expanded multigraph. -/
def pairCopySet {n : Nat} (es : List (SupportEdge n)) (U : Shore n)
    (F : ExpandedBoundarySelection es U) : GraphCopySelection es := fun c =>
  edgeIsInternal U (unitCopyRecord es c) || globalBoundarySelection es U F c

private theorem pair_copy_indicator {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U) (c : GraphCopy es) :
    (if pairCopySet es U F c then (1 : Nat) else 0) =
      (if edgeIsInternal U (unitCopyRecord es c) then 1 else 0) +
      (if globalBoundarySelection es U F c then 1 else 0) := by
  have hc := global_boundary_selection_crosses es U F c
  unfold pairCopySet edgeIsInternal
  unfold edgeCrosses at hc
  cases hu : U (unitCopyRecord es c).u <;>
    cases hv : U (unitCopyRecord es c).v <;>
    cases hF : globalBoundarySelection es U F c <;> simp_all

/-- Disjointness of internal and boundary copies gives the exact numerator. -/
theorem pair_copy_set_size {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U) :
    copySetSize es (pairCopySet es U F) =
      internalMultiplicity es U + expandedBoundaryCount es U F := by
  unfold copySetSize
  rw [← sum_indicator_shore,funext (pair_copy_indicator es U F),sum_add_shore,
    sum_indicator_shore,sum_indicator_shore]
  change (expandedInternalCopies es U).length +
    (selectedUnitCopies (es.map SupportEdge.multiplicity) (globalBoundarySelection es U F)).length = _
  rw [expanded_internal_count_eq,← expanded_boundary_count_global_cardinality]

private theorem pair_matching_copy_bound {n : Nat} (es : List (SupportEdge n))
    (U : Shore n) (F : ExpandedBoundarySelection es U) (M : GraphCopySelection es)
    (c : GraphCopy es) :
    2*(if M c && pairCopySet es U F c then (1 : Nat) else 0) ≤
      (if M c then copyShoreIncidence es U c else 0) +
      (if globalBoundarySelection es U F c then 1 else 0) := by
  have hc := global_boundary_selection_crosses es U F c
  unfold pairCopySet copyShoreIncidence edgeIsInternal
  unfold edgeCrosses at hc
  cases hm : M c <;> cases hu : U (unitCopyRecord es c).u <;>
    cases hv : U (unitCopyRecord es c).v <;>
    cases hF : globalBoundarySelection es U F c <;> simp_all

/-- The genuine combinatorial odd-pair inequality before rounding. -/
theorem matching_pair_double_bound {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U) (M : GraphCopySelection G.support)
    (hM : IsFMatching G.support G.capacity M) :
    2*matchingIntersectionSize G.support M (pairCopySet G.support U F) ≤
      shoreCapacity G U + expandedBoundaryCount G.support U F := by
  have h := sum_le_shore (allUnitCopies (G.support.map SupportEdge.multiplicity))
    (fun c => 2*(if M c && pairCopySet G.support U F c then (1 : Nat) else 0))
    (fun c => (if M c then copyShoreIncidence G.support U c else 0) +
      (if globalBoundarySelection G.support U F c then 1 else 0))
    (fun c _ => pair_matching_copy_bound G.support U F M c)
  rw [sum_mul_shore,sum_indicator_shore,sum_add_shore,
    ← selected_copy_shore_degree,sum_indicator_shore] at h
  have hs := sum_le_shore (selectedVertices U) (selectedCopyDegree G.support M) G.capacity
    (fun v _ => hM v)
  change _ ≤ shoreCapacity G U at hs
  have hx := expanded_boundary_count_global_cardinality G.support U F
  change expandedBoundaryCount G.support U F = copySetSize G.support
    (globalBoundarySelection G.support U F) at hx
  change 2*matchingIntersectionSize G.support M (pairCopySet G.support U F) ≤
    _+copySetSize G.support (globalBoundarySelection G.support U F) at h
  rw [← hx] at h
  omega

/-- Integrality yields the floor-normalized matching cap. On odd totals this
improves the real-valued half-total bound by one half. -/
theorem matching_pair_floor_bound {n : Nat} (G : CompactInstance n) (U : Shore n)
    (F : ExpandedBoundarySelection G.support U) (M : GraphCopySelection G.support)
    (hM : IsFMatching G.support G.capacity M) :
    matchingIntersectionSize G.support M (pairCopySet G.support U F) ≤
      (shoreCapacity G U + expandedBoundaryCount G.support U F)/2 := by
  have h := matching_pair_double_bound G U F M hM
  omega

end Paper2
