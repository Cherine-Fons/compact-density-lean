import Paper2.StoredShoreCost
import Paper2.ManuscriptBitMeasure

/-!
Explicit bit bounds for the new stored-shore materialization pass.  Its actual
new payload is Boolean; its size, indices and iterator-position quantities are
bounded by the original vertex count.  The bounds use the project's conventions
`magnitudeBitLength z = z.natAbs.log2 + 1` and a further sign bit for
`signedBitLength`.  Ghost operation counters and native allocator/runtime data
are not execution integers of the stated RAM algorithm.
-/

namespace Paper2
namespace StoredShoreCost

open OracleRAM

/-- A materialization control value bounded by n has polynomial input length. -/
theorem control_magnitude_bits {n : Nat} (G : CompactInstance n) (z : Nat)
    (hz : z ≤ n) :
    magnitudeBitLength (z : Int) ≤ compactInputSize G + 1 := by
  have hn := compact_input_dominates_dimension G
  have hl := Nat.log2_le_self z
  unfold incidenceDimension at hn
  simp only [magnitudeBitLength, Int.natAbs_natCast]
  omega

theorem control_signed_bits {n : Nat} (G : CompactInstance n) (z : Nat)
    (hz : z ≤ n) :
    signedBitLength (z : Int) ≤ compactInputSize G + 2 := by
  have h := control_magnitude_bits G z hz
  unfold signedBitLength
  omega

/-- Direct comparison to the rounded manuscript measure needs no graph weights. -/
theorem control_graph_bits {n : Nat} (G : CompactInstance n) (z : Nat)
    (hz : z ≤ n) :
    magnitudeBitLength (z : Int) ≤ roundedGraphDataSize G + 1 ∧
    signedBitLength (z : Int) ≤ roundedGraphDataSize G + 2 := by
  have hm := Nat.mul_le_mul_left (n + G.support.length)
    (show 1 ≤ (n + 1).log2 + 1 by omega)
  simp only [Nat.mul_one] at hm
  have hl := Nat.log2_le_self z
  simp only [magnitudeBitLength, signedBitLength, Int.natAbs_natCast]
  unfold roundedGraphDataSize
  omega

/-- The length of the actual returned characteristic vector is covered. -/
theorem materialize_storage_bits {n : Nat} (G : CompactInstance n) (U : CountedShore n) :
    magnitudeBitLength ((materialize U).value.toArray.size : Int) ≤ compactInputSize G + 1 ∧
    signedBitLength ((materialize U).value.toArray.size : Int) ≤ compactInputSize G + 2 := by
  rw [materialize_storage]
  exact ⟨control_magnitude_bits G n (Nat.le_refl n),
    control_signed_bits G n (Nat.le_refl n)⟩

/-- Every actual source-read, table-write and later lookup index has this bound. -/
theorem source_index_bits {n : Nat} (G : CompactInstance n) (v : Fin n) :
    magnitudeBitLength (v.val : Int) ≤ compactInputSize G + 1 ∧
    signedBitLength (v.val : Int) ≤ compactInputSize G + 2 := by
  have hv := Nat.le_of_lt (source_index_bound v)
  exact ⟨control_magnitude_bits G v.val hv, control_signed_bits G v.val hv⟩

/-- Every prefix/suffix position of the supplied iterator is bounded, including
the initial and terminal states of the actual pass. -/
theorem pass_control_bits {n : Nat} (G : CompactInstance n)
    (processed remaining : List (Fin n))
    (h : List.finRange n = processed ++ remaining) :
    magnitudeBitLength (processed.length : Int) ≤ compactInputSize G + 1 ∧
    signedBitLength (processed.length : Int) ≤ compactInputSize G + 2 ∧
    magnitudeBitLength (remaining.length : Int) ≤ compactInputSize G + 1 ∧
    signedBitLength (remaining.length : Int) ≤ compactInputSize G + 2 := by
  obtain ⟨hp, hr⟩ := pass_control_bounds processed remaining h
  exact ⟨control_magnitude_bits G _ hp, control_signed_bits G _ hp,
    control_magnitude_bits G _ hr, control_signed_bits G _ hr⟩

/-- Boolean payloads need one magnitude bit; their optional signed integer view
uses the project's extra sign bit. No larger numeric value is stored. -/
theorem boolean_cell_bits (b : Bool) :
    magnitudeBitLength (b.toNat : Int) = 1 ∧ signedBitLength (b.toNat : Int) = 2 := by
  cases b <;> decide

/-- The payload bound holds at every materialization prefix, even before all
vertices have been overwritten. -/
theorem pass_boolean_bits {n : Nat} (U : CountedShore n) (vs : List (Fin n))
    (table : Vector Bool n) (v : Fin n) :
    magnitudeBitLength ((read (pass U vs table).value v).toNat : Int) = 1 ∧
    signedBitLength ((read (pass U vs table).value v).toNat : Int) = 2 :=
  boolean_cell_bits _

theorem materialize_boolean_bits {n : Nat} (U : CountedShore n) (v : Fin n) :
    magnitudeBitLength ((read (materialize U).value v).toNat : Int) = 1 ∧
    signedBitLength ((read (materialize U).value v).toNat : Int) = 2 :=
  boolean_cell_bits _

end StoredShoreCost
end Paper2
