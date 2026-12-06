import Paper2.StrongBranchSolver

/-! Explicit support-length and logarithm work to initialize the strong fuel.
The logarithm is taken only of a support dimension, never a capacity label. -/
namespace Paper2
namespace BranchRAM

def lengthCounted {α : Type} : List α → Nat × Nat
  | [] => (0,1)
  | _ :: xs => let rest := lengthCounted xs; (rest.1+1,rest.2+2)

theorem length_counted_value {α : Type} (xs : List α) : (lengthCounted xs).1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lengthCounted,ih]

theorem length_counted_operations {α : Type} (xs : List α) :
    (lengthCounted xs).2 = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lengthCounted,ih]; omega

def log2Counted (n : Nat) : Nat × Nat :=
  if h : 2 ≤ n then
    let rest := log2Counted (n/2)
    (rest.1+1,rest.2+4)
  else (0,2)
termination_by n
decreasing_by exact Nat.log2_terminates n h

theorem log2_counted_value (n : Nat) : (log2Counted n).1 = n.log2 := by
  rw [log2Counted,Nat.log2_def]
  split
  · simp only
    rw [log2_counted_value (n/2)]
  · rfl
termination_by n
decreasing_by exact Nat.log2_terminates n ‹2 ≤ n›

theorem log2_counted_operations (n : Nat) : (log2Counted n).2 = 4*n.log2+2 := by
  rw [log2Counted,Nat.log2_def]
  split
  · simp only
    rw [log2_counted_operations (n/2)]
    omega
  · rfl
termination_by n
decreasing_by exact Nat.log2_terminates n ‹2 ≤ n›

def fuelCounted {n : Nat} (G : CompactInstance n) : Nat × Nat :=
  let size := lengthCounted G.support
  let M := n+size.1+1
  let lg := log2Counted (9*M)
  (2*(M+1)*(lg.1+1)+1,size.2+lg.2+12)

theorem fuel_counted_value {n : Nat} (G : CompactInstance n) :
    (fuelCounted G).1 = strongBranchFuel G := by
  rw [strong_branch_fuel_formula]
  simp [fuelCounted,length_counted_value,log2_counted_value,incidenceDimension]

theorem fuel_counted_operations {n : Nat} (G : CompactInstance n) :
    (fuelCounted G).2 ≤ 40*(incidenceDimension G+1) := by
  have hl := Nat.log2_le_self (9*incidenceDimension G)
  have hm : G.support.length ≤ incidenceDimension G := by unfold incidenceDimension; omega
  simp only [fuelCounted,length_counted_value,length_counted_operations,log2_counted_operations]
  change 2*G.support.length+1+(4*(9*incidenceDimension G).log2+2)+12 ≤ _
  omega

theorem fuel_counted_le_fuel {n : Nat} (G : CompactInstance n) :
    (fuelCounted G).2 ≤ 20*strongBranchFuel G := by
  have hc := fuel_counted_operations G
  have hm := Nat.mul_le_mul_left (2*(incidenceDimension G+1))
    (show 1 ≤ (9*incidenceDimension G).log2+1 by omega)
  rw [Nat.mul_one] at hm
  rw [strong_branch_fuel_formula]
  omega

end BranchRAM
end Paper2
