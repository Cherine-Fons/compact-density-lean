import Paper2.OracleParityCost
import Paper2.OracleTerminalCost

/-! Actual sign-routed network construction and atomic endpoint contraction,
with every degree scan, endpoint membership test and finite idxOf included. -/

namespace Paper2
namespace OracleRAM

def coefficientCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (v : Fin n) : Int × Nat :=
  let d := degreeCounted v G.support
  let f := G.capacity v
  let z := match j with
    | .low0 | .low1 => (A+(B : Int))*(f : Int)-A*(d.1 : Int)
    | .high0 | .high1 => -(B : Int)*(d.1 : Int)-A*(f : Int)
  (z, d.2+8)

theorem coefficient_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (v : Fin n) :
    (coefficientCounted G j A B v).1 = clearedResidualCoefficient G j A B v := by
  cases j <;> simp [coefficientCounted, degree_counted_value, clearedResidualCoefficient]

theorem coefficient_counted_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (v : Fin n) :
    (coefficientCounted G j A B v).2 = 8*G.support.length+9 := by
  simp [coefficientCounted, degree_counted_operations]

def spokeCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (v : Fin n) : Cut.Edge (RoutedVertex n) × Nat :=
  let z := coefficientCounted G j A B v
  ((if z.1 < 0 then ⟨.source,.original v,z.1.natAbs⟩ else ⟨.original v,.sink,z.1.natAbs⟩), z.2+5)

theorem spoke_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (v : Fin n) :
    (spokeCounted G j A B v).1 = signedSpoke (clearedResidualCoefficient G j A B) v := by
  simp [spokeCounted, coefficient_counted_value, signedSpoke]

theorem spoke_counted_operations {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (v : Fin n) :
    (spokeCounted G j A B v).2 = 8*G.support.length+14 := by
  simp [spokeCounted, coefficient_counted_operations]

def routedNetworkCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) : List (Cut.Edge (RoutedVertex n)) × Nat :=
  let support := mapCounted (fun e => (supportCutEdge B e, 6)) G.support
  let spokes := mapCounted (spokeCounted G j A B) (List.finRange n)
  (support.1++spokes.1, support.2+spokes.2+G.support.length+2*n+5)

theorem routed_network_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) : (routedNetworkCounted G j A B).1 = branchResidualNetwork G j A B := by
  simp [routedNetworkCounted, map_counted_value, spoke_counted_value,
    branchResidualNetwork, signRoutedEdges]

def routedConstructionBudget (n m : Nat) : Nat := n*(8*m+19)+10*m+7

theorem routed_network_counted_charge {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) :
    (routedNetworkCounted G j A B).2 ≤ routedConstructionBudget n G.support.length := by
  have hs := map_counted_bound (fun e => (supportCutEdge B e, 6)) G.support 6
    (fun _ _ => Nat.le_refl _)
  have hv := map_counted_bound (spokeCounted G j A B) (List.finRange n) (8*G.support.length+14)
    (fun v _ => Nat.le_of_eq (spoke_counted_operations G j A B v))
  simp only [List.length_finRange] at hv
  dsimp only [routedNetworkCounted]
  unfold routedConstructionBudget
  simp only [Nat.mul_add] at *
  omega

def routedContractCounted {n : Nat} (I O : List (Fin n)) :
    RoutedVertex n → ContractVertex I O × Nat
  | .source => (.source, 1)
  | .sink => (.sink, 1)
  | .original v => contractedVertexCounted I O v

theorem routed_contract_counted_value {n : Nat} (I O : List (Fin n)) (v : RoutedVertex n) :
    (routedContractCounted I O v).1 = contractRoutedVertex I O v := by
  cases v <;> simp [routedContractCounted, contractRoutedVertex, contracted_vertex_counted_value]

theorem routed_contract_counted_bound {n : Nat} (I O : List (Fin n)) (v : RoutedVertex n) :
    (routedContractCounted I O v).2 ≤ 3*(I.length+O.length)+5 := by
  cases v with
  | source => simp [routedContractCounted]
  | sink => simp [routedContractCounted]
  | original v => exact contracted_vertex_counted_bound I O v

def atomicEdgeCounted {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) (e : Cut.Edge (RoutedVertex n)) :
    Cut.Edge (Fin E.vertices.length) × Nat :=
  let l := routedContractCounted I O e.left
  let r := routedContractCounted I O e.right
  (⟨E.encode l.1,E.encode r.1,e.capacity⟩,
    l.2+r.2+(indexCounted l.1 E.vertices).2+(indexCounted r.1 E.vertices).2+8)

theorem atomic_edge_counted_value {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) (e : Cut.Edge (RoutedVertex n)) :
    (atomicEdgeCounted I O E e).1 = Cut.mapEdge E.encode (Cut.mapEdge (contractRoutedVertex I O) e) := by
  simp [atomicEdgeCounted, routed_contract_counted_value, Cut.mapEdge]

theorem atomic_edge_counted_bound {n : Nat} (I O : List (Fin n))
    (E : VertexEnumeration (ContractVertex I O)) (e : Cut.Edge (RoutedVertex n)) :
    (atomicEdgeCounted I O E e).2 ≤ 6*(I.length+O.length+E.vertices.length)+20 := by
  have hl := routed_contract_counted_bound I O e.left
  have hr := routed_contract_counted_bound I O e.right
  have hi := index_counted_bound (routedContractCounted I O e.left).1 E.vertices
  have hj := index_counted_bound (routedContractCounted I O e.right).1 E.vertices
  dsimp only [atomicEdgeCounted]
  omega

def atomicNetworkCounted {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    List (Cut.Edge (Fin (contractEnumeration F.inside F.outside).vertices.length)) × Nat :=
  let routed := routedNetworkCounted G j A B
  let E := contractEnumeration F.inside F.outside
  let encoded := mapCounted (atomicEdgeCounted F.inside F.outside E) routed.1
  (encoded.1, routed.2+encoded.2+enumerationCharge F.inside F.outside+4)

theorem atomic_network_counted_value {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    (atomicNetworkCounted G j A B F).1 = encodedAtomicNetwork G j A B F := by
  simp [atomicNetworkCounted, map_counted_value, atomic_edge_counted_value,
    routed_network_counted_value, encodedAtomicNetwork, atomicResidualNetwork,
    contractEdges, List.map_map, Function.comp_def]

def atomicConstructionBudget (n m L : Nat) : Nat :=
  routedConstructionBudget n m+(m+n)*(6*(L+n+2)+23)+n*(3*L+12)+16

theorem atomic_network_counted_charge {n : Nat} (G : CompactInstance n) (j : DensityBranch)
    (A : Int) (B : Nat) (F : AtomicDescriptor n) :
    (atomicNetworkCounted G j A B F).2 ≤
      atomicConstructionBudget n G.support.length (F.inside.length+F.outside.length) := by
  have hr := routed_network_counted_charge G j A B
  have he := map_counted_bound
    (atomicEdgeCounted F.inside F.outside (contractEnumeration F.inside F.outside))
    (routedNetworkCounted G j A B).1
    (6*(F.inside.length+F.outside.length+(contractEnumeration F.inside F.outside).vertices.length)+20)
    (fun e _ => atomic_edge_counted_bound F.inside F.outside _ e)
  rw [routed_network_counted_value, branch_residual_edge_count] at he
  have henum := enumeration_charge_bound F.inside F.outside
  have hn := contract_enumeration_size F.inside F.outside
  have hm := Nat.mul_le_mul_left (G.support.length+n)
    (show 6*(F.inside.length+F.outside.length+(contractEnumeration F.inside F.outside).vertices.length)+20+3 ≤
      6*(F.inside.length+F.outside.length+n+2)+23 by omega)
  dsimp only [atomicNetworkCounted]
  rw [routed_network_counted_value]
  unfold atomicConstructionBudget
  omega

end OracleRAM
end Paper2
