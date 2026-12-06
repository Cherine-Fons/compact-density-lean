import Paper2.CachedTrimmedInstance

/-!
Linear clipping/isolate-deletion preprocessing in the same indexed unit-cost
RAM model as DegreeCost and DensityRAM. The capacity input and resulting
capacity function are indexed table reads. Construction of the canonical
vertex iterator and the attached support iterator is charged linearly. Array
initialization is charged by writes and loop tests.

The three fixed-size output arrays are rank, clipped capacity, and inverse
vertex map. Only their first `count` new-vertex entries are used. A sequential
checked write costs at most three primitives (comparison, branch, write).
An edge reconstruction reads its three fields, reads two rank cells, and
constructs one constant-size support record. No idxOf, list indexed access,
degree sum, or copy expansion occurs in the counted value computation.

The two `.operations` fields of Counted and all proof terms are ghost data.
These are arithmetic/comparison RAM bounds, not Lean runtime or bit costs.
-/

namespace Paper2
namespace TrimRAM
open UnitCost

def survivors {n : Nat} (degrees : Vector Nat n) : List (Fin n) → Counted (Nat × List (Fin n))
  | [] => ⟨(0,[]),1⟩
  | v::vs =>
      let read := step (degreeRead degrees v)
      let positive := step (decide (0 < read.value))
      let rest := survivors degrees vs
      if positive.value then
        let next := step (rest.value.1+1)
        let output := step (v::rest.value.2)
        ⟨(next.value,output.value),1+read.operations+positive.operations+1+
          rest.operations+next.operations+output.operations⟩
      else ⟨rest.value,1+read.operations+positive.operations+1+rest.operations⟩

@[simp] theorem survivors_refines {n : Nat} (degrees : Vector Nat n) (vs : List (Fin n)) :
    (survivors degrees vs).value=cachedSurvivors degrees vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : 0 < degreeRead degrees v <;> simp [survivors,cachedSurvivors,step,ih,h]

theorem survivors_operations {n : Nat} (degrees : Vector Nat n) (vs : List (Fin n)) :
    (survivors degrees vs).operations ≤ 6*vs.length+1 := by
  induction vs with
  | nil => simp [survivors]
  | cons v vs ih =>
    by_cases h : 0 < degreeRead degrees v <;> simp [survivors,step,h] <;> omega

def ranks {n : Nat} : List (Fin n) → Nat → Vector Nat n → Counted (Vector Nat n)
  | [],_,table => ⟨table,1⟩
  | v::vs,k,table =>
      let cell := step v.val
      let updated := step (table.set cell.value k v.isLt)
      let next := step (k+1)
      let rest := ranks vs next.value updated.value
      ⟨rest.value,1+cell.operations+updated.operations+next.operations+rest.operations⟩

@[simp] theorem ranks_refines {n : Nat} (vs : List (Fin n)) (k : Nat) (table : Vector Nat n) :
    (ranks vs k table).value=assignVertexRanks vs k table := by
  induction vs generalizing k table with
  | nil => rfl
  | cons v vs ih => simp [ranks,assignVertexRanks,step,ih]

theorem ranks_operations {n : Nat} (vs : List (Fin n)) (k : Nat) (table : Vector Nat n) :
    (ranks vs k table).operations=4*vs.length+1 := by
  induction vs generalizing k table with
  | nil => rfl
  | cons v vs ih => simp [ranks,step,ih]; omega

/-- A checked indexed write with its comparison, branch and write exposed in
the constant cost. The out-of-range case is an allowed overcount. -/
def checkedWrite {n : Nat} (table : Vector Nat n) (k x : Nat) : Counted (Vector Nat n) :=
  ⟨table.setIfInBounds k x,3⟩

def sequential {n : Nat} (value : Fin n → Counted Nat) :
    List (Fin n) → Nat → Vector Nat n → Counted (Vector Nat n)
  | [],_,table => ⟨table,1⟩
  | v::vs,k,table =>
      let x := value v
      let updated := checkedWrite table k x.value
      let next := step (k+1)
      let rest := sequential value vs next.value updated.value
      ⟨rest.value,1+x.operations+updated.operations+next.operations+rest.operations⟩

@[simp] theorem sequential_refines {n : Nat} (value : Fin n → Counted Nat)
    (vs : List (Fin n)) (k : Nat) (table : Vector Nat n) :
    (sequential value vs k table).value=assignSequentialValues (fun v => (value v).value) vs k table := by
  induction vs generalizing k table with
  | nil => rfl
  | cons v vs ih => simp [sequential,checkedWrite,step,assignSequentialValues,ih]

theorem sequential_operations {n : Nat} (value : Fin n → Counted Nat) (c : Nat)
    (hc : ∀ v, (value v).operations ≤ c) (vs : List (Fin n)) (k : Nat) (table : Vector Nat n) :
    (sequential value vs k table).operations ≤ (c+5)*vs.length+1 := by
  induction vs generalizing k table with
  | nil => simp [sequential]
  | cons v vs ih =>
    have h := hc v
    have ht := ih (k+1) (table.setIfInBounds k (value v).value)
    simp only [sequential,checkedWrite,step,List.length_cons]
    simp only [Nat.mul_add,Nat.mul_one]
    omega

def clippedValue {n : Nat} (G : CompactInstance n) (degrees : Vector Nat n) (v : Fin n) : Counted Nat :=
  let f := step (G.capacity v)
  let d := step (degreeRead degrees v)
  let compare := step (decide (f.value ≤ d.value))
  ⟨if compare.value then f.value else d.value,f.operations+d.operations+compare.operations+1⟩

@[simp] theorem clipped_value_refines {n : Nat} (G : CompactInstance n)
    (degrees : Vector Nat n) (v : Fin n) :
    (clippedValue G degrees v).value=min (G.capacity v) (degreeRead degrees v) := by
  by_cases h : G.capacity v ≤ degreeRead degrees v <;> simp [clippedValue,step,Nat.min_def,h]

@[simp] theorem clipped_value_operations {n : Nat} (G : CompactInstance n)
    (degrees : Vector Nat n) (v : Fin n) : (clippedValue G degrees v).operations=4 := rfl

def cache {n : Nat} (G : CompactInstance n) : Counted (TrimCacheData n) :=
  let degrees := DegreeCost.build G
  let vertices : Counted (List (Fin n)) := ⟨List.finRange n,2*n+2⟩
  let keep := survivors degrees.value vertices.value
  let rankInitial : Counted (Vector Nat n) := ⟨Vector.replicate n 0,2*n+1⟩
  let capInitial : Counted (Vector Nat n) := ⟨Vector.replicate n 0,2*n+1⟩
  let decodeInitial : Counted (Vector Nat n) := ⟨Vector.replicate n 0,2*n+1⟩
  let rank := ranks keep.value.2 0 rankInitial.value
  let capacity := sequential (clippedValue G degrees.value) keep.value.2 0 capInitial.value
  let decode := sequential (fun v => step v.val) keep.value.2 0 decodeInitial.value
  ⟨⟨keep.value.1,rank.value,capacity.value,decode.value⟩,
    degrees.operations+vertices.operations+keep.operations+rankInitial.operations+capInitial.operations+decodeInitial.operations+
      rank.operations+capacity.operations+decode.operations+1⟩

@[simp] theorem cache_refines {n : Nat} (G : CompactInstance n) : (cache G).value=trimCacheData G := by
  simp [cache,trimCacheData,DegreeCost.build_value,clipped_value_refines,step]

theorem cache_operations {n : Nat} (G : CompactInstance n) :
    (cache G).operations ≤ 35*n+10*G.support.length+12 := by
  have hs := survivors_operations (DegreeCost.build G).value (List.finRange n)
  have hl : ((survivors (DegreeCost.build G).value (List.finRange n)).value.2).length ≤ n := by
    rw [survivors_refines,DegreeCost.build_value,cached_survivors_correct]
    exact trim_count_le G.support
  have hc := sequential_operations (clippedValue G (DegreeCost.build G).value) 4
    (fun v => by rw [clipped_value_operations]; exact Nat.le_refl _)
    (survivors (DegreeCost.build G).value (List.finRange n)).value.2 0 (Vector.replicate n 0)
  have hd := sequential_operations (fun v : Fin n => step v.val) 1 (fun _ => Nat.le_refl _)
    (survivors (DegreeCost.build G).value (List.finRange n)).value.2 0 (Vector.replicate n 0)
  simp only [List.length_finRange] at hs
  simp only [cache,DegreeCost.build_operations,ranks_operations]
  omega

/-- A support record reconstruction comprises three field reads, two indexed
rank reads and one constant-size record constructor. -/
def edge {n : Nat} (G : CompactInstance n) (d : TrimCacheData n) (hd : ValidTrimCache G d)
    (e : {e // e ∈ G.support}) : Counted (SupportEdge (trimCount G.support)) :=
  ⟨cachedTrimEdge G d hd e.val e.property,6⟩

def edges {n : Nat} (G : CompactInstance n) (d : TrimCacheData n) (hd : ValidTrimCache G d) :
    List {e // e ∈ G.support} → Counted (List (SupportEdge (trimCount G.support)))
  | [] => ⟨[],1⟩
  | e::es =>
      let record := edge G d hd e
      let rest := edges G d hd es
      let output := step (record.value::rest.value)
      ⟨output.value,1+record.operations+rest.operations+output.operations⟩

@[simp] theorem edges_refines {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) (es : List {e // e ∈ G.support}) :
    (edges G d hd es).value=es.map (fun e => cachedTrimEdge G d hd e.val e.property) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [edges,edge,step,ih]

theorem edges_operations {n : Nat} (G : CompactInstance n) (d : TrimCacheData n)
    (hd : ValidTrimCache G d) (es : List {e // e ∈ G.support}) :
    (edges G d hd es).operations=8*es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [edges,edge,step,ih]; omega

def build {n : Nat} (G : CompactInstance n) : Counted ActiveCapacityInput :=
  let data := cache G
  let hd : ValidTrimCache G data.value := by rw [cache_refines]; exact trim_cache_valid G
  let records : Counted (List {e // e ∈ G.support}) := ⟨G.support.attach,2*G.support.length+1⟩
  let support := edges G data.value hd records.value
  let hs : support.value=cachedTrimSupport G data.value hd := edges_refines G data.value hd G.support.attach
  ⟨cachedActiveFromSupport G data.value hd support.value hs,
    data.operations+records.operations+support.operations+2⟩

theorem build_refines {n : Nat} (G : CompactInstance n) :
    (build G).value=⟨trimCount G.support,clippedTrimmedInstance G,clipped_trimmed_active G⟩ :=
  cached_active_from_support_refines _ _ _ _ _

theorem build_operations {n : Nat} (G : CompactInstance n) :
    (build G).operations ≤ 35*n+20*G.support.length+16 := by
  have h := cache_operations G
  simp only [build,edges_operations,List.length_attach]
  omega

def prepare {n : Nat} (G : CapacityInput n) : Counted (Option ActiveCapacityInput) :=
  if h : G.support=[] then ⟨none,2⟩ else
    let ready := build (G.toCompact h)
    ⟨some ready.value,ready.operations+3⟩

theorem prepare_refines {n : Nat} (G : CapacityInput n) : (prepare G).value=prepareCapacityInput G := by
  unfold prepare prepareCapacityInput
  split
  · rfl
  · simp only [build_refines]
    rfl

/-- Complete preprocessing, including materialized new capacities and inverse
vertex lookup, has a binary-magnitude-independent linear RAM bound. -/
theorem prepare_operations_linear {n : Nat} (G : CapacityInput n) :
    (prepare G).operations ≤ 40*(n+G.support.length+1) := by
  unfold prepare
  split
  · change 2≤_
    omega
  · rename_i h
    have hb := build_operations (G.toCompact h)
    change (build (G.toCompact h)).operations+3≤_
    change (build (G.toCompact h)).operations≤35*n+20*G.support.length+16 at hb
    omega

end TrimRAM
end Paper2
