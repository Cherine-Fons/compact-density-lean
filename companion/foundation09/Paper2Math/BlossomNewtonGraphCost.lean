import Paper2Math.BlossomNewtonGraphSolver
import Paper2.StandardBranchFuel

/-!
Counted outer execution with materialized Boolean witnesses. The oracle model
returns actual arrays and refines the concrete LRT solver. Local scalar scans
charge their list traversal and array reads; degree setup, parameter arithmetic
and support-only fuel construction are included separately.
-/
noncomputable section
namespace Paper2Math.BlossomGraphCost
open Paper2
open Paper2.UnitCost
open Paper2Math.BlossomNewton
open Paper2Math.BlossomGraph
open Paper2Math.WYZReal

abbrev PackedPair {n : Nat} (G : CompactInstance n) := Vector Bool n × Vector Bool G.support.length

def erasePair {n : Nat} (G : CompactInstance n) (p : PackedPair G) : WholeClass.Pair G :=
  (fun v => p.1[v.val],fun i => p.2[i.val])

def packPair {n : Nat} (G : CompactInstance n) (p : WholeClass.Pair G) : PackedPair G :=
  (Vector.ofFn p.1,Vector.ofFn p.2)

theorem erase_pack {n : Nat} (G : CompactInstance n) (p : WholeClass.Pair G) :
    erasePair G (packPair G p)=p := by
  apply Prod.ext <;> funext i <;> simp [erasePair,packPair]

def arrayShore {n : Nat} (p : Vector Bool n) : OracleRAM.CountedShore n := fun v => (p[v.val],1)

def internalCounted {n : Nat} (p : Vector Bool n) : List (SupportEdge n) → Nat × Nat
  | [] => (0,1)
  | e::es =>
    let a := p[e.u.val]
    let b := p[e.v.val]
    let rest := internalCounted p es
    ((if a && b then e.multiplicity else 0)+rest.1,rest.2+10)

theorem internal_value {n : Nat} (p : Vector Bool n) (es : List (SupportEdge n)) :
    (internalCounted p es).1=internalMultiplicity es (fun v => p[v.val]) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (if p[e.u.val] && p[e.v.val] then e.multiplicity else 0) + (internalCounted p es).1 =
      edgeInternalCount (fun v => p[v.val]) e + internalMultiplicity es (fun v => p[v.val])
    rw [ih]
    rfl

theorem internal_operations {n : Nat} (p : Vector Bool n) (es : List (SupportEdge n)) :
    (internalCounted p es).2=10*es.length+1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [internalCounted,List.length_cons,ih]; omega

/-- Reading support index i traverses at most i+1 list cells. The two
charged actions per preceding cell are its index test and next-cell read. -/
def supportRead {n : Nat} (G : CompactInstance n) (i : Fin G.support.length) : Nat × Nat :=
  ((WholeClass.edgeAt G i).multiplicity,2*i.val+3)

theorem support_read_bound {n : Nat} (G : CompactInstance n) (i : Fin G.support.length) :
    (supportRead G i).2 ≤ 2*G.support.length+3 := by
  have h := i.isLt
  simp only [supportRead]
  omega

def scalars {n : Nat} (G : CompactInstance n) (p : PackedPair G) : (Int × Int) × Nat :=
  let s := OracleRAM.selectedSumCounted (arrayShore p.1) (fun v => (G.capacity v,1)) (List.finRange n)
  let e := internalCounted p.1 G.support
  let f := OracleRAM.selectedSumCounted (arrayShore p.2) (supportRead G) (List.finRange G.support.length)
  ((2*((e.1:Int)+(f.1:Int)),(s.1:Int)+(f.1:Int)-1),s.2+e.2+f.2+4*n+4*G.support.length+12)

theorem scalars_value {n : Nat} (G : CompactInstance n) (p : PackedPair G) :
    (scalars G p).1=(WholeClass.A G (erasePair G p),WholeClass.B G (erasePair G p)) := by
  have hs := OracleRAM.selected_sum_counted_value (arrayShore p.1)
    (fun v => (G.capacity v,1)) (List.finRange n)
  have hf := OracleRAM.selected_sum_counted_value (arrayShore p.2)
    (supportRead G) (List.finRange G.support.length)
  simp only [scalars,hs,hf,internal_value,WholeClass.A,WholeClass.B,
    WholeClass.selectedQ,shoreCapacity,selectedVertices,erasePair,supportRead]
  rfl

def scalarBudget (n m : Nat) : Nat := 12*n+2*m*m+24*m+15

theorem scalars_operations {n : Nat} (G : CompactInstance n) (p : PackedPair G) :
    (scalars G p).2 ≤ scalarBudget n G.support.length := by
  have hs := OracleRAM.selected_sum_counted_bound (arrayShore p.1)
    (fun v => (G.capacity v,1)) (List.finRange n) 1 1 (fun _ => le_refl _) (fun _ => le_refl _)
  have hf := OracleRAM.selected_sum_counted_bound (arrayShore p.2)
    (supportRead G) (List.finRange G.support.length) 1 (2*G.support.length+3)
    (fun _ => le_refl _) (support_read_bound G)
  simp only [List.length_finRange] at hs hf
  simp only [scalars,internal_operations,scalarBudget]
  nlinarith

def residual {n : Nat} (G : CompactInstance n) (p : StoredParameter) (x : PackedPair G) : Int × Nat :=
  let ab := scalars G x
  (p.numerator*ab.1.2-(p.denominator:Int)*ab.1.1,ab.2+5)

theorem residual_value {n : Nat} (G : CompactInstance n) (p : StoredParameter) (x : PackedPair G) :
    (residual G p x).1=rawResidual (family G) p (erasePair G x) := by
  simp only [residual,scalars_value,rawResidual,family]

theorem residual_operations {n : Nat} (G : CompactInstance n) (p : StoredParameter) (x : PackedPair G) :
    (residual G p x).2 ≤ scalarBudget n G.support.length+5 :=
  Nat.add_le_add_right (scalars_operations G x) 5

structure Model {n : Nat} (G : CompactInstance n) (ha : Active G) where
  solveCounted : StoredParameter → Counted (Option (PackedPair G))
  refines : ∀ p, (solveCounted p).value.map (erasePair G)=(oracle G ha).solve p
  operationBound : Nat
  operations_le : ∀ p, realValue (base G) ≤ realValue p →
    (solveCounted p).operations ≤ operationBound

end Paper2Math.BlossomGraphCost
