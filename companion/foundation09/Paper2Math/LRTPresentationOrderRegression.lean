import Paper2Math.LRTPresentationOrder

/-! Equal fees on two crossing support records of the same unit triangle.
The two inputs exchange just those records. Both answers select position zero,
which is a different physical edge after the permutation. -/
noncomputable section
namespace Paper2Math.LRTOrderRegression
open Paper2 Paper2Math.LRT Paper2Math.LRT.RAM Paper2Math.LRTWholeClass
open Paper2Math.LRTWholeClass.RAM

def tieTriangle (reverse : Bool) : CompactInstance 3 where
  support := if reverse then
    [⟨0,2,by decide,1,by decide⟩,⟨0,1,by decide,1,by decide⟩,⟨1,2,by decide,1,by decide⟩]
    else [⟨0,1,by decide,1,by decide⟩,⟨0,2,by decide,1,by decide⟩,⟨1,2,by decide,1,by decide⟩]
  support_nonempty := by cases reverse <;> decide
  support_simple := by cases reverse <;> decide
  capacity v := if v=0 then 2 else 1
  capacity_pos := by intro v; split <;> decide

def reducedTriangle (reverse : Bool) : ReducedInstance (Fin 4) (Edge (tieTriangle reverse)) :=
  let G := tieTriangle reverse
  let index := edgeIndex G
  let D := (originalTableCharged G (cacheInputs G).1 2 1).1.toInstance index
  (normalizeTableCharged D index).1.toInstance index D.order

def triangleQuery (v : Fin 4) : Bool × Nat := (decide (v = 0),1)

theorem tied_triangle_first_endpoint :
    (localSolveCharged (reducedTriangle false) triangleQuery).1 =
      some {Sum.inl ⟨0,by decide⟩} ∧
    (localSolveCharged (reducedTriangle true) triangleQuery).1 =
      some {Sum.inl ⟨0,by decide⟩} ∧
    (tieTriangle false).support[0].v.val = 1 ∧ (tieTriangle true).support[0].v.val = 2 := by
  simp only [local_solve_charged_value,reducedTriangle,normalize_table_charged_value,original_table_value]
  decide

theorem tied_triangle_equal_fees :
    (eligibleCharged (reducedTriangle false) triangleQuery).1 = [.inl ⟨0,by decide⟩,.inl ⟨1,by decide⟩] ∧
    (eligibleCharged (reducedTriangle true) triangleQuery).1 = [.inl ⟨0,by decide⟩,.inl ⟨1,by decide⟩] ∧
    (reducedTriangle false).fee (.inl ⟨0,by decide⟩) = (reducedTriangle false).fee (.inl ⟨1,by decide⟩) ∧
    (reducedTriangle true).fee (.inl ⟨0,by decide⟩) = (reducedTriangle true).fee (.inl ⟨1,by decide⟩) := by
  simp only [eligible_charged_value,reducedTriangle,normalize_table_charged_value,original_table_value]
  decide

/-- Two unit spokes have equally cheap, distinct fundamental cuts.  The
current split emits the child edge before the bridge, so vertex 2 wins. -/
def tieSpokes : ReducedInstance (Fin 3) (Fin 2) where
  order := InputOrder.natural 2
  left _ := 0
  right i := i.succ
  weight _ := 1
  fee _ := 0
  allowed _ := true
  terminal _ := 0

def spokeCoordinates (U : Shore 3) : Bool × Bool := (U 1,U 2)

theorem tied_tree_shores :
    let B := actualBasis (0 : Fin 3) tieSpokes
    ((scanCandidates tieSpokes B).map (fun p => (spokeCoordinates p.1,
      blossomCost tieSpokes p.1 p.2))) = [((false,true),1),((true,false),1)] := by
  decide +kernel

theorem tied_tree_first_shore :
    (fullReducedCharged (0 : Fin 3) tieSpokes).1.map (fun p => spokeCoordinates p.1) =
      some (false,true) := by
  rw [full_reduced_charged_value]
  decide +kernel

end Paper2Math.LRTOrderRegression
