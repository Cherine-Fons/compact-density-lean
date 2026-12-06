import Paper2.CapacityClipping

/-!
Copy-by-copy transport of genuine fractional edge colorings across a vertex
reindexing. Support records retain their order and multiplicity. The explicit
copy bijection is built recursively, not assumed as an interface field.
-/

namespace Paper2

inductive SupportRelabeling {n k : Nat} (decode : Fin k → Fin n) :
    List (SupportEdge n) → List (SupportEdge k) → Type
  | nil : SupportRelabeling decode [] []
  | cons {e : SupportEdge n} {f : SupportEdge k}
      {es : List (SupportEdge n)} {fs : List (SupportEdge k)}
      (multiplicity : e.multiplicity=f.multiplicity)
      (first : decode f.u=e.u) (second : decode f.v=e.v)
      (tail : SupportRelabeling decode es fs) :
      SupportRelabeling decode (e::es) (f::fs)

namespace SupportRelabeling

def forward {decode : Fin k → Fin n} {es fs} (R : SupportRelabeling decode es fs) :
    GraphCopy es → GraphCopy fs :=
  match R with
  | .nil => fun c => nomatch c
  | .cons hq _ _ tail => fun c =>
      match c with
      | .here i => .here (Fin.cast hq i)
      | .there d => .there (tail.forward d)

def backward {decode : Fin k → Fin n} {es fs} (R : SupportRelabeling decode es fs) :
    GraphCopy fs → GraphCopy es :=
  match R with
  | .nil => fun c => nomatch c
  | .cons hq _ _ tail => fun c =>
      match c with
      | .here i => .here (Fin.cast hq.symm i)
      | .there d => .there (tail.backward d)

theorem backward_forward {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (c : GraphCopy es) :
    R.backward (R.forward c)=c := by
  induction R with
  | nil => cases c
  | cons hq hu hv tail ih =>
    cases c with
    | here i => rfl
    | there c => exact congrArg UnitCopy.there (ih c)

theorem forward_backward {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (c : GraphCopy fs) :
    R.forward (R.backward c)=c := by
  induction R with
  | nil => cases c
  | cons hq hu hv tail ih =>
    cases c with
    | here i => rfl
    | there c => exact congrArg UnitCopy.there (ih c)

theorem forward_record_endpoints {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (c : GraphCopy es) :
    decode (unitCopyRecord fs (R.forward c)).u=(unitCopyRecord es c).u ∧
    decode (unitCopyRecord fs (R.forward c)).v=(unitCopyRecord es c).v := by
  induction R with
  | nil => cases c
  | cons hq hu hv tail ih =>
    cases c with
    | here i => exact ⟨hu,hv⟩
    | there c => exact ih c

private theorem fin_range_cast {a b : Nat} (h : a=b) :
    (List.finRange a).map (Fin.cast h)=List.finRange b := by
  cases h
  simp

theorem forward_enumeration {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) :
    (allUnitCopies (es.map SupportEdge.multiplicity)).map R.forward =
      allUnitCopies (fs.map SupportEdge.multiplicity) := by
  induction R with
  | nil => rfl
  | cons hq hu hv tail ih =>
    rename_i e f es fs
    dsimp only [forward]
    change (((List.finRange e.multiplicity).map UnitCopy.here ++
      (allUnitCopies (es.map SupportEdge.multiplicity)).map UnitCopy.there).map
      (fun c : UnitCopy (e.multiplicity :: es.map SupportEdge.multiplicity) => match c with
        | .here i => UnitCopy.here (qs := fs.map SupportEdge.multiplicity) (Fin.cast hq i)
        | .there d => UnitCopy.there (q := f.multiplicity) (tail.forward d))) =
      (List.finRange f.multiplicity).map UnitCopy.here ++
        (allUnitCopies (fs.map SupportEdge.multiplicity)).map UnitCopy.there
    rw [List.map_append,List.map_map,List.map_map]
    have hh := congrArg (List.map (UnitCopy.here (qs := fs.map SupportEdge.multiplicity)))
      (fin_range_cast hq)
    have ht := congrArg (List.map (UnitCopy.there (q := f.multiplicity))) ih
    simp only [List.map_map,Function.comp_def] at hh ht
    exact congr (congrArg List.append hh) ht

def selection {decode : Fin k → Fin n} {es fs} (R : SupportRelabeling decode es fs)
    (M : GraphCopySelection es) : GraphCopySelection fs := fun c => M (R.backward c)

def unselection {decode : Fin k → Fin n} {es fs} (R : SupportRelabeling decode es fs)
    (M : GraphCopySelection fs) : GraphCopySelection es := fun c => M (R.forward c)

theorem selection_unselection {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (M : GraphCopySelection fs) :
    R.selection (R.unselection M)=M := by
  funext c
  simp [selection,unselection,forward_backward]

theorem unselection_selection {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (M : GraphCopySelection es) :
    R.unselection (R.selection M)=M := by
  funext c
  simp [selection,unselection,backward_forward]

theorem copy_incident_forward {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (hinj : Function.Injective decode)
    (i : Fin k) (c : GraphCopy es) :
    copyIncident fs i (R.forward c)=copyIncident es (decode i) c := by
  have hrec := R.forward_record_endpoints c
  have hu : (unitCopyRecord fs (R.forward c)).u=i ↔ (unitCopyRecord es c).u=decode i := by
    constructor
    · intro h; rw [← hrec.1,h]
    · intro h; apply hinj; rw [hrec.1,h]
  have hv : (unitCopyRecord fs (R.forward c)).v=i ↔ (unitCopyRecord es c).v=decode i := by
    constructor
    · intro h; rw [← hrec.2,h]
    · intro h; apply hinj; rw [hrec.2,h]
  simp only [copyIncident,hu,hv]

theorem selected_degree {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (hinj : Function.Injective decode)
    (M : GraphCopySelection es) (i : Fin k) :
    selectedCopyDegree fs (R.selection M) i=selectedCopyDegree es M (decode i) := by
  unfold selectedCopyDegree copySetSize
  rw [← R.forward_enumeration,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro c _
  simp [selection,backward_forward,R.copy_incident_forward hinj]

theorem matching_iff {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (hinj : Function.Injective decode)
    (hcover : ∀ v, 0 < vertexDegree es v → ∃ i, decode i=v)
    (f : Fin n → Nat) (M : GraphCopySelection es) :
    IsFMatching es f M ↔ IsFMatching fs (fun i => f (decode i)) (R.selection M) := by
  constructor
  · intro h i
    rw [R.selected_degree hinj]
    exact h (decode i)
  · intro h v
    by_cases hv : 0 < vertexDegree es v
    · obtain ⟨i,hi⟩ := hcover v hv
      have hh := h i
      change selectedCopyDegree fs (R.selection M) i ≤ f (decode i) at hh
      rw [R.selected_degree hinj,hi] at hh
      exact hh
    · have hz : vertexDegree es v=0 := by omega
      rw [isolated_selected_degree_zero es M v hz]
      exact Nat.zero_le _

def weights {decode : Fin k → Fin n} {es fs} (R : SupportRelabeling decode es fs)
    (w : FractionalColoringWeights es) : FractionalColoringWeights fs :=
  w.map (fun p => (R.selection p.1,p.2))

def unweights {decode : Fin k → Fin n} {es fs} (R : SupportRelabeling decode es fs)
    (w : FractionalColoringWeights fs) : FractionalColoringWeights es :=
  w.map (fun p => (R.unselection p.1,p.2))

theorem weights_unweights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : FractionalColoringWeights fs) :
    R.weights (R.unweights w)=w := by
  simp [weights,unweights,List.map_map,Function.comp_def,selection_unselection]

theorem unweights_weights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : FractionalColoringWeights es) :
    R.unweights (R.weights w)=w := by
  simp [weights,unweights,List.map_map,Function.comp_def,unselection_selection]

theorem total_weights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : FractionalColoringWeights es) :
    coloringTotal (R.weights w)=coloringTotal w := by
  simp [coloringTotal,weights,List.map_map,Function.comp_def]

theorem total_unweights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : FractionalColoringWeights fs) :
    coloringTotal (R.unweights w)=coloringTotal w := by
  simp [coloringTotal,unweights,List.map_map,Function.comp_def]

theorem coverage_weights {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (w : FractionalColoringWeights es)
    (c : GraphCopy fs) : copyCoverage fs (R.weights w) c=copyCoverage es w (R.backward c) := by
  simp [copyCoverage,weights,selection,List.map_map,Function.comp_def]
  rfl

theorem coloring_iff {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (hinj : Function.Injective decode)
    (hcover : ∀ v, 0 < vertexDegree es v → ∃ i, decode i=v)
    (f : Fin n → Nat) (w : FractionalColoringWeights es) :
    IsFractionalColoring es f w ↔ IsFractionalColoring fs (fun i => f (decode i)) (R.weights w) := by
  constructor
  · rintro ⟨hw,hc⟩
    constructor
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ⟨(hw q hq).1,(R.matching_iff hinj hcover f q.1).mp (hw q hq).2⟩
    · intro c
      rw [R.coverage_weights]
      exact hc _
  · rintro ⟨hw,hc⟩
    constructor
    · intro p hp
      have hh := hw (R.selection p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
      exact ⟨hh.1,(R.matching_iff hinj hcover f p.1).mpr hh.2⟩
    · intro c
      have hh := hc (R.forward c)
      rw [R.coverage_weights,R.backward_forward] at hh
      exact hh

theorem index_iff {decode : Fin k → Fin n} {es fs}
    (R : SupportRelabeling decode es fs) (hinj : Function.Injective decode)
    (hcover : ∀ v, 0 < vertexDegree es v → ∃ i, decode i=v)
    (f : Fin n → Nat) (t : Rat) :
    IsFractionalIndex es f t ↔ IsFractionalIndex fs (fun i => f (decode i)) t := by
  constructor
  · rintro ⟨w,hw,ht,hmin⟩
    refine ⟨R.weights w,(R.coloring_iff hinj hcover f w).mp hw,?_,?_⟩
    · rw [R.total_weights]; exact ht
    · intro w' hw'
      have hh : IsFractionalColoring es f (R.unweights w') :=
        (R.coloring_iff hinj hcover f _).mpr (by simpa only [R.weights_unweights] using hw')
      have hb := hmin _ hh
      rwa [R.total_unweights] at hb
  · rintro ⟨w,hw,ht,hmin⟩
    refine ⟨R.unweights w,?_,?_,?_⟩
    · exact (R.coloring_iff hinj hcover f _).mpr (by simpa only [R.weights_unweights] using hw)
    · rw [R.total_unweights]; exact ht
    · intro w' hw'
      have hb := hmin (R.weights w') ((R.coloring_iff hinj hcover f _).mp hw')
      rwa [R.total_weights] at hb

end SupportRelabeling
end Paper2
