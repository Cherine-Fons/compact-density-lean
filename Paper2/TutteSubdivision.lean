import Paper2.MatchingPolytopeBoundary

/-!
Length-three Tutte subdivision for the capacitated matching polytope.
Every original edge copy has its own two incidence vertices and its own
three subdivided edges. No parallel copies are identified. The weights are
`x(e), 1-x(e), x(e)` and both new vertex capacities are one.

The floor constraint theorem below is an unconditional reduction of ALL
subdivision shore inequalities to the original box and set-pair inequalities.
It does not assume the matching polytope theorem or a convex decomposition.
-/
namespace Paper2

/-- Vertices of the actual length-three incidence gadget. -/
abbrev SubdivisionVertex {n : Nat} (es : List (SupportEdge n)) :=
  Fin n ⊕ (GraphCopy es × Bool)

/-- Each distinguishable original copy has a left, middle, and right edge. -/
abbrev SubdivisionEdge {n : Nat} (es : List (SupportEdge n)) :=
  GraphCopy es × Fin 3

/-- Original-to-left-incidence, incidence-to-incidence, right-incidence-to-original. -/
def subdivisionLeft {n : Nat} (es : List (SupportEdge n))
    (e : SubdivisionEdge es) : SubdivisionVertex es :=
  if e.2.val=0 then .inl (unitCopyRecord es e.1).u
  else if e.2.val=1 then .inr (e.1,false) else .inr (e.1,true)

def subdivisionRight {n : Nat} (es : List (SupportEdge n))
    (e : SubdivisionEdge es) : SubdivisionVertex es :=
  if e.2.val=0 then .inr (e.1,false)
  else if e.2.val=1 then .inr (e.1,true) else .inl (unitCopyRecord es e.1).v

theorem subdivision_loopless {n : Nat} (es : List (SupportEdge n))
    (e : SubdivisionEdge es) : subdivisionLeft es e ≠ subdivisionRight es e := by
  obtain ⟨c,i,hi⟩ := e
  match i with
  | 0 => simp [subdivisionLeft,subdivisionRight]
  | 1 => simp [subdivisionLeft,subdivisionRight]
  | 2 => simp [subdivisionLeft,subdivisionRight]

def subdivisionWeight {n : Nat} (es : List (SupportEdge n)) (x : GraphCopy es → Rat)
    (e : SubdivisionEdge es) : Rat := if e.2.val=1 then 1-x e.1 else x e.1

def subdivisionCapacity {n : Nat} (es : List (SupportEdge n)) (f : Fin n → Nat) :
    SubdivisionVertex es → Nat
  | .inl v => f v
  | .inr _ => 1

def subdivisionVertices {n : Nat} (es : List (SupportEdge n)) : List (SubdivisionVertex es) :=
  (List.finRange n).map Sum.inl ++
  (allUnitCopies (es.map SupportEdge.multiplicity)).flatMap
    (fun c => [.inr (c,false),.inr (c,true)])

def subdivisionEdges {n : Nat} (es : List (SupportEdge n)) : List (SubdivisionEdge es) :=
  (allUnitCopies (es.map SupportEdge.multiplicity)).flatMap
    (fun c => [(c,0),(c,1),(c,2)])

/-- True exactly for a crossing copy with its near incidence vertex alone selected. -/
def subdivisionBoundaryBit (u v a b : Bool) : Bool :=
  (u && !v && a && !b) || (v && !u && b && !a)

/-- An odd incidence selection that is not the canonical near crossing choice. -/
def subdivisionBadBit (u v a b : Bool) : Bool :=
  (a != b) && !(subdivisionBoundaryBit u v a b)

/-- The exact contribution of the three actual subdivided edges to an induced shore. -/
def subdivisionEdgeMass (u v a b : Bool) (x : Rat) : Rat :=
  (if u && a then x else 0) + (if a && b then 1-x else 0) +
    (if b && v then x else 0)

/-- The local normalization inequality. The extra bad-bit unit retains the
rounding margin when normalizing a shore changes its parity. -/
theorem subdivision_edge_normalization (u v a b : Bool) (x : Rat)
    (hx : 0≤x ∧ x≤1) :
    2*subdivisionEdgeMass u v a b x + (subdivisionBoundaryBit u v a b).toNat +
      (subdivisionBadBit u v a b).toNat ≤
      2*(if (u && v) || subdivisionBoundaryBit u v a b then x else 0) +
        (a.toNat+b.toNat : Nat) := by
  cases u <;> cases v <;> cases a <;> cases b <;>
    simp [subdivisionEdgeMass,subdivisionBoundaryBit,subdivisionBadBit] <;> grind

/-- The bad bit records exactly the change in the odd-set parity. -/
theorem subdivision_edge_parity (u v a b : Bool) :
    (a.toNat+b.toNat)%2 =
      ((subdivisionBoundaryBit u v a b).toNat+(subdivisionBadBit u v a b).toNat)%2 := by
  cases u <;> cases v <;> cases a <;> cases b <;> decide

private theorem sum_bool_card {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map (fun a => (p a).toNat)).sum=(xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases hp : p a <;> simp [hp,ih] <;> grind <;> omega

private theorem sum_filter_mass {α : Type} (xs : List α) (p : α → Bool) (x : α → Rat) :
    (xs.map (fun a => if p a then x a else 0)).sum=((xs.filter p).map x).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases hp : p a <;> simp [hp,ih] <;> grind

private theorem subdivision_sum_parity {α : Type} (xs : List α)
    (u v a b : α → Bool) :
    (xs.map (fun c => (a c).toNat+(b c).toNat)).sum%2 =
      ((xs.map (fun c => (subdivisionBoundaryBit (u c) (v c) (a c) (b c)).toNat)).sum+
       (xs.map (fun c => (subdivisionBadBit (u c) (v c) (a c) (b c)).toNat)).sum)%2 := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have h := subdivision_edge_parity (u c) (v c) (a c) (b c)
    omega

private theorem subdivision_sum_normalization {α : Type} (xs : List α)
    (u v a b : α → Bool) (x : α → Rat) (hx : ∀ c ∈ xs, 0≤x c ∧ x c≤1) :
    2*(xs.map (fun c => subdivisionEdgeMass (u c) (v c) (a c) (b c) (x c))).sum +
      ((xs.map (fun c => (subdivisionBoundaryBit (u c) (v c) (a c) (b c)).toNat)).sum : Nat) +
      ((xs.map (fun c => (subdivisionBadBit (u c) (v c) (a c) (b c)).toNat)).sum : Nat) ≤
    2*(xs.map (fun c => if (u c && v c) || subdivisionBoundaryBit (u c) (v c) (a c) (b c)
      then x c else 0)).sum +
      ((xs.map (fun c => (a c).toNat+(b c).toNat)).sum : Nat) := by
  induction xs with
  | nil => simp; grind
  | cons c xs ih =>
    have hp := subdivision_edge_normalization (u c) (v c) (a c) (b c) (x c) (hx c (by simp))
    have ht := ih (fun d hd => hx d (by simp [hd]))
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add]
    grind

/-- Integer floors absorb exactly the parity correction supplied by the bad count. -/
theorem subdivision_floor_transport (f s c b : Nat) (h : s%2=(c+b)%2) :
    2*((f+c)/2)+s ≤ 2*((f+s)/2)+c+b := by omega

/-- Project a gadget shore to its original vertices. -/
def subdivisionOriginalShore {n : Nat} {es : List (SupportEdge n)}
    (S : SubdivisionVertex es → Bool) : Shore n := fun v => S (.inl v)

def subdivisionBoundarySelection {n : Nat} (es : List (SupportEdge n))
    (S : SubdivisionVertex es → Bool) : GraphCopySelection es := fun c =>
  subdivisionBoundaryBit (S (.inl (unitCopyRecord es c).u))
    (S (.inl (unitCopyRecord es c).v)) (S (.inr (c,false))) (S (.inr (c,true)))

def subdivisionBadSelection {n : Nat} (es : List (SupportEdge n))
    (S : SubdivisionVertex es → Bool) : GraphCopySelection es := fun c =>
  subdivisionBadBit (S (.inl (unitCopyRecord es c).u))
    (S (.inl (unitCopyRecord es c).v)) (S (.inr (c,false))) (S (.inr (c,true)))

theorem subdivision_boundary_crosses {n : Nat} (es : List (SupportEdge n))
    (S : SubdivisionVertex es → Bool) (c : GraphCopy es)
    (hc : subdivisionBoundarySelection es S c=true) :
    edgeCrosses (subdivisionOriginalShore S) (unitCopyRecord es c)=true := by
  unfold subdivisionBoundarySelection subdivisionBoundaryBit at hc
  unfold edgeCrosses subdivisionOriginalShore
  cases hu : S (.inl (unitCopyRecord es c).u) <;>
    cases hv : S (.inl (unitCopyRecord es c).v) <;> simp_all

/-- The canonical crossing subset, represented in the manuscript's exact boundary-copy type. -/
def subdivisionBoundary {n : Nat} (es : List (SupportEdge n))
    (S : SubdivisionVertex es → Bool) : ExpandedBoundarySelection es (subdivisionOriginalShore S) :=
  fun c => subdivisionBoundarySelection es S
    (liftFilteredUnitCopy (edgeCrosses (subdivisionOriginalShore S)) es c)

theorem subdivision_boundary_global {n : Nat} (es : List (SupportEdge n))
    (S : SubdivisionVertex es → Bool) :
    globalBoundarySelection es (subdivisionOriginalShore S) (subdivisionBoundary es S)=
      subdivisionBoundarySelection es S :=
  global_boundary_selection_roundtrip es (subdivisionOriginalShore S)
    (subdivisionBoundarySelection es S) (subdivision_boundary_crosses es S)

/-- Literal capacity sum on the enumerated gadget vertices. -/
def subdivisionShoreCapacity {n : Nat} (G : CompactInstance n)
    (S : SubdivisionVertex G.support → Bool) : Nat :=
  (((subdivisionVertices G.support).filter S).map
    (subdivisionCapacity G.support G.capacity)).sum

/-- Literal induced-edge mass on the enumerated gadget edges. -/
def subdivisionShoreMass {n : Nat} (es : List (SupportEdge n)) (x : GraphCopy es → Rat)
    (S : SubdivisionVertex es → Bool) : Rat :=
  (((subdivisionEdges es).filter (fun e => S (subdivisionLeft es e) && S (subdivisionRight es e))).map
    (subdivisionWeight es x)).sum

private theorem subdivision_capacity_sum_aux {n : Nat} (es : List (SupportEdge n))
    (f : Fin n → Nat) (S : SubdivisionVertex es → Bool) (cs : List (GraphCopy es)) :
    ((((cs.flatMap fun c => [Sum.inr (c,false),Sum.inr (c,true)]).filter S).map
       (subdivisionCapacity es f)).sum)=
    (cs.map (fun c => (S (.inr (c,false))).toNat+(S (.inr (c,true))).toNat)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.filter_append,List.map_append,List.sum_append,ih]
    cases h0 : S (.inr (c,false)) <;> cases h1 : S (.inr (c,true)) <;>
      simp [h0,h1,subdivisionCapacity]

/-- The capacity total counts every incidence vertex separately. -/
theorem subdivision_shore_capacity_formula {n : Nat} (G : CompactInstance n)
    (S : SubdivisionVertex G.support → Bool) :
    subdivisionShoreCapacity G S=shoreCapacity G (subdivisionOriginalShore S)+
      ((allUnitCopies (G.support.map SupportEdge.multiplicity)).map (fun c =>
        (S (.inr (c,false))).toNat+(S (.inr (c,true))).toNat)).sum := by
  unfold subdivisionShoreCapacity subdivisionVertices
  rw [List.filter_append,List.map_append,List.sum_append,subdivision_capacity_sum_aux]
  congr 1
  simp only [List.filter_map,List.map_map,shoreCapacity,selectedVertices,
    subdivisionCapacity,Function.comp_def]
  rfl

private theorem subdivision_mass_sum_aux {n : Nat} (es : List (SupportEdge n))
    (x : GraphCopy es → Rat) (S : SubdivisionVertex es → Bool) (cs : List (GraphCopy es)) :
    ((((cs.flatMap fun c => [(c,(0:Fin 3)),(c,1),(c,2)]).filter
      (fun e => S (subdivisionLeft es e) && S (subdivisionRight es e))).map
      (subdivisionWeight es x)).sum)=
    (cs.map (fun c => subdivisionEdgeMass
      (S (.inl (unitCopyRecord es c).u)) (S (.inl (unitCopyRecord es c).v))
      (S (.inr (c,false))) (S (.inr (c,true))) (x c))).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.filter_append,List.map_append,List.sum_append,ih]
    simp only [subdivisionLeft,subdivisionRight]
    cases hu : S (.inl (unitCopyRecord es c).u) <;>
      cases hv : S (.inl (unitCopyRecord es c).v) <;>
      cases h0 : S (.inr (c,false)) <;> cases h1 : S (.inr (c,true)) <;>
      simp [hu,hv,h0,h1,subdivisionEdgeMass,subdivisionWeight] <;> grind

theorem subdivision_shore_mass_formula {n : Nat} (es : List (SupportEdge n))
    (x : GraphCopy es → Rat) (S : SubdivisionVertex es → Bool) :
    subdivisionShoreMass es x S=
    ((allUnitCopies (es.map SupportEdge.multiplicity)).map (fun c => subdivisionEdgeMass
      (S (.inl (unitCopyRecord es c).u)) (S (.inl (unitCopyRecord es c).v))
      (S (.inr (c,false))) (S (.inr (c,true))) (x c))).sum :=
  subdivision_mass_sum_aux es x S _

/-- Every induced-shore floor bound of the concrete incidence gadget follows
from the original constraints, including the parity lost under naive normalization. -/
theorem subdivision_floor_constraints {n : Nat} (G : CompactInstance n)
    (x : GraphCopy G.support → Rat) (hx : MatchingPolytopeConstraints G x)
    (S : SubdivisionVertex G.support → Bool) :
    subdivisionShoreMass G.support x S ≤ (subdivisionShoreCapacity G S/2 : Nat) := by
  let cs := allUnitCopies (G.support.map SupportEdge.multiplicity)
  let u := fun c => S (.inl (unitCopyRecord G.support c).u)
  let v := fun c => S (.inl (unitCopyRecord G.support c).v)
  let a := fun c => S (.inr (c,false))
  let b := fun c => S (.inr (c,true))
  let F := subdivisionBoundary G.support S
  let U := subdivisionOriginalShore S
  let s := (cs.map fun c => (a c).toNat+(b c).toNat).sum
  let k := (cs.map fun c => (subdivisionBoundaryBit (u c) (v c) (a c) (b c)).toNat).sum
  let bad := (cs.map fun c => (subdivisionBadBit (u c) (v c) (a c) (b c)).toNat).sum
  have hk : k=expandedBoundaryCount G.support U F := by
    rw [expanded_boundary_count_global_cardinality,subdivision_boundary_global]
    exact sum_bool_card cs (subdivisionBoundarySelection G.support S)
  have hpar : s%2=(k+bad)%2 := subdivision_sum_parity cs u v a b
  have hsum := subdivision_sum_normalization cs u v a b x (fun c _ => hx.1 c)
  have hp := hx.2.2 U F
  have hmass : (cs.map (fun c => if (u c && v c) || subdivisionBoundaryBit (u c) (v c) (a c) (b c)
      then x c else 0)).sum=copyMass G.support x (pairCopySet G.support U F) := by
    unfold copyMass pairCopySet
    rw [subdivision_boundary_global]
    exact sum_filter_mass cs (fun c => (u c && v c) || subdivisionBoundaryBit (u c) (v c) (a c) (b c)) x
  have hleft : (cs.map fun c => subdivisionEdgeMass (u c) (v c) (a c) (b c) (x c)).sum=
      subdivisionShoreMass G.support x S := (subdivision_shore_mass_formula G.support x S).symm
  change 2*(cs.map (fun c => subdivisionEdgeMass (u c) (v c) (a c) (b c) (x c))).sum + (k : Rat)+(bad : Rat) ≤ _ at hsum
  rw [hmass,hleft] at hsum
  have hn := subdivision_floor_transport (shoreCapacity G U) s k bad hpar
  have hnr : ((2*((shoreCapacity G U+k)/2)+s : Nat) : Rat) ≤
      ((2*((shoreCapacity G U+s)/2)+k+bad : Nat) : Rat) := Rat.natCast_le_natCast.mpr hn
  simp only [Rat.natCast_add,Rat.natCast_mul] at hnr
  rw [← hk] at hp
  rw [subdivision_shore_capacity_formula]
  change subdivisionShoreMass G.support x S ≤ ((shoreCapacity G U+s)/2 : Nat)
  change 2*subdivisionShoreMass G.support x S + (k : Rat)+(bad : Rat) ≤
      2*copyMass G.support x (pairCopySet G.support U F)+(s : Rat) at hsum
  grind

/-- Every gadget coordinate is nonnegative under the original edge box. -/
theorem subdivision_weight_nonnegative {n : Nat} (es : List (SupportEdge n))
    (x : GraphCopy es → Rat) (hx : ∀ c, 0≤x c ∧ x c≤1) (e : SubdivisionEdge es) :
    0≤subdivisionWeight es x e := by
  unfold subdivisionWeight
  split
  · have := (hx e.1).2; grind
  · exact (hx e.1).1

/-- Literal incident mass in the enumerated gadget edge universe. -/
noncomputable def subdivisionDegreeMass {n : Nat} (es : List (SupportEdge n))
    (x : GraphCopy es → Rat) (v : SubdivisionVertex es) : Rat := by
  classical
  exact (((subdivisionEdges es).filter
    (fun e => decide (subdivisionLeft es e=v ∨ subdivisionRight es e=v))).map
      (subdivisionWeight es x)).sum

private theorem sum_indicator_rat {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (a : α) (q : Rat) :
    (xs.map (fun w => if a=w then q else 0)).sum = if a∈xs then q else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp hnd
    by_cases hax : a=x
    · subst a
      simp [ih hn.2,hn.1]; grind
    · simp [hax,ih hn.2]; grind

private theorem subdivision_degree_sum_aux {n : Nat} (es : List (SupportEdge n))
    [DecidableEq (GraphCopy es)] (x : GraphCopy es → Rat) (v : SubdivisionVertex es) (cs : List (GraphCopy es)) :
    ((((cs.flatMap fun c => [(c,(0:Fin 3)),(c,1),(c,2)]).filter
      (fun e => decide (subdivisionLeft es e=v ∨ subdivisionRight es e=v))).map
      (subdivisionWeight es x)).sum)=
    (cs.map (fun c =>
      (if Sum.inl (unitCopyRecord es c).u=v ∨ Sum.inr (c,false)=v then x c else 0) +
      (if Sum.inr (c,false)=v ∨ Sum.inr (c,true)=v then 1-x c else 0) +
      (if Sum.inr (c,true)=v ∨ Sum.inl (unitCopyRecord es c).v=v then x c else 0))).sum := by
  classical
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.filter_append,List.map_append,List.sum_append,ih]
    simp only [subdivisionLeft,subdivisionRight]
    by_cases h0 : Sum.inl (unitCopyRecord es c).u=v ∨ Sum.inr (c,false)=v <;>
      by_cases h1 : Sum.inr (c,false)=v ∨ Sum.inr (c,true)=v <;>
      by_cases h2 : Sum.inr (c,true)=v ∨ Sum.inl (unitCopyRecord es c).v=v <;>
      simp [h0,h1,h2,subdivisionWeight] <;> grind

/-- At an original vertex, the gadget has exactly the old incident mass. -/
theorem subdivision_original_degree {n : Nat} (es : List (SupportEdge n))
    (x : GraphCopy es → Rat) (v : Fin n) :
    subdivisionDegreeMass es x (.inl v)=copyMass es x (copyIncident es v) := by
  classical
  unfold subdivisionDegreeMass subdivisionEdges
  rw [subdivision_degree_sum_aux]
  have he (c : GraphCopy es) :
      (if Sum.inl (unitCopyRecord es c).u= (Sum.inl v : SubdivisionVertex es) ∨ Sum.inr (c,false)= (Sum.inl v : SubdivisionVertex es) then x c else 0) +
      (if Sum.inr (c,false)= (Sum.inl v : SubdivisionVertex es) ∨ Sum.inr (c,true)= (Sum.inl v : SubdivisionVertex es) then 1-x c else 0) +
      (if Sum.inr (c,true)= (Sum.inl v : SubdivisionVertex es) ∨ Sum.inl (unitCopyRecord es c).v= (Sum.inl v : SubdivisionVertex es) then x c else 0) =
      (if copyIncident es v c then x c else 0) := by
    have hlo := (unitCopyRecord es c).oriented
    by_cases hu : (unitCopyRecord es c).u=v <;> by_cases hv : (unitCopyRecord es c).v=v <;>
      simp [hu,hv,copyIncident] <;> grind
  simp only [he]
  exact sum_filter_mass _ _ _

/-- Both incidence vertices are exactly saturated in the fractional lift. -/
theorem subdivision_incidence_degree {n : Nat} (es : List (SupportEdge n))
    (x : GraphCopy es → Rat) (c : GraphCopy es) (b : Bool) :
    subdivisionDegreeMass es x (.inr (c,b))=1 := by
  classical
  unfold subdivisionDegreeMass subdivisionEdges
  rw [subdivision_degree_sum_aux]
  have he (d : GraphCopy es) :
      (if Sum.inl (unitCopyRecord es d).u= (Sum.inr (c,b) : SubdivisionVertex es) ∨ Sum.inr (d,false)= (Sum.inr (c,b) : SubdivisionVertex es) then x d else 0) +
      (if Sum.inr (d,false)= (Sum.inr (c,b) : SubdivisionVertex es) ∨ Sum.inr (d,true)= (Sum.inr (c,b) : SubdivisionVertex es) then 1-x d else 0) +
      (if Sum.inr (d,true)= (Sum.inr (c,b) : SubdivisionVertex es) ∨ Sum.inl (unitCopyRecord es d).v= (Sum.inr (c,b) : SubdivisionVertex es) then x d else 0) =
      (if c=d then 1 else 0) := by
    by_cases h : c=d
    · subst d
      cases b <;> simp <;> grind
    · cases b <;> simp [h,Ne.symm h] <;> grind
  simp only [he]
  rw [sum_indicator_rat _ (all_unit_copies_nodup _) c 1]
  simp only [mem_all_unit_copies,ite_true]

/-- The complete concrete subdivision constraints: nonnegative edge weights,
vertex capacities, exact incidence saturation, and every floor-set inequality. -/
theorem subdivision_constraints {n : Nat} (G : CompactInstance n)
    (x : GraphCopy G.support → Rat) (hx : MatchingPolytopeConstraints G x) :
    (∀ e, 0≤subdivisionWeight G.support x e) ∧
    (∀ v, subdivisionDegreeMass G.support x v≤(subdivisionCapacity G.support G.capacity v : Rat)) ∧
    (∀ c b, subdivisionDegreeMass G.support x (.inr (c,b))=1) ∧
    (∀ S, subdivisionShoreMass G.support x S≤(subdivisionShoreCapacity G S/2 : Nat)) := by
  refine ⟨subdivision_weight_nonnegative G.support x hx.1,?_,subdivision_incidence_degree G.support x,subdivision_floor_constraints G x hx⟩
  intro v
  cases v with
  | inl v => simpa [subdivision_original_degree,subdivisionCapacity] using hx.2.1 v
  | inr p =>
      obtain ⟨c,b⟩ := p
      simp only [subdivision_incidence_degree,subdivisionCapacity]
      exact Rat.le_refl

end Paper2
