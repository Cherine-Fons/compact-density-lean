import Paper2.DKNVGeometricBound

/-! The fixed bilinear lift for standard Newton progress determinants.
The two signed products use 2M² ternary coordinates, as in WYZ Section 3.
No coefficient is assumed positive before taking its absolute value. -/
namespace Paper2
namespace WYZ
open DKNV

def tensorWeights (cs hs : List Rat) : List Rat :=
  cs.flatMap (fun c => hs.map (fun h => c*h))

def tensorBits (xs ys : List Bool) : List Bool :=
  xs.flatMap (fun x => ys.map (fun y => x && y))

theorem tensor_weights_length (cs hs : List Rat) :
    (tensorWeights cs hs).length = cs.length * hs.length := by
  induction cs with
  | nil => simp [tensorWeights]
  | cons c cs ih =>
    change (hs.map (fun h => c*h) ++ tensorWeights cs hs).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

theorem tensor_bits_length (xs ys : List Bool) :
    (tensorBits xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [tensorBits]
  | cons x xs ih =>
    change (ys.map (fun y => x && y) ++ tensorBits xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

theorem rational_binary_dot_append (ws vs : List Rat) (xs ys : List Bool)
    (hlen : ws.length = xs.length) :
    rationalBinaryDot (ws++vs) (xs++ys) =
      rationalBinaryDot ws xs + rationalBinaryDot vs ys := by
  induction ws generalizing xs with
  | nil =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst xs
    simp only [List.nil_append,rationalBinaryDot]
    grind
  | cons w ws ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have ht : ws.length=xs.length := by simpa using hlen
      simp only [List.cons_append,rationalBinaryDot,ih xs ht]
      grind

theorem tensor_row_dot (c : Rat) (hs : List Rat) (x : Bool) (ys : List Bool) :
    rationalBinaryDot (hs.map (fun h => c*h)) (ys.map (fun y => x && y)) =
      (if x then c else 0) * rationalBinaryDot hs ys := by
  induction hs generalizing ys with
  | nil => simp [rationalBinaryDot]
  | cons h hs ih =>
    cases ys with
    | nil => simp [rationalBinaryDot]
    | cons y ys =>
      have ht := ih ys
      cases x <;> cases y <;> simp_all [rationalBinaryDot] <;> grind

theorem tensor_dot (cs hs : List Rat) (xs ys : List Bool)
    (hc : cs.length=xs.length) (hh : hs.length=ys.length) :
    rationalBinaryDot (tensorWeights cs hs) (tensorBits xs ys) =
      rationalBinaryDot cs xs * rationalBinaryDot hs ys := by
  induction cs generalizing xs with
  | nil =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using hc.symm)
    subst xs
    simp [tensorWeights,tensorBits,rationalBinaryDot]
  | cons c cs ih =>
    cases xs with
    | nil => simp at hc
    | cons x xs =>
      have ht : cs.length=xs.length := by simpa using hc
      simp only [tensorWeights,tensorBits,List.flatMap_cons]
      rw [rational_binary_dot_append _ _ _ _ (by simpa using hh),tensor_row_dot]
      change (if x then c else 0)*rationalBinaryDot hs ys +
        rationalBinaryDot (tensorWeights cs hs) (tensorBits xs ys) = _
      rw [ih xs ht]
      simp only [rationalBinaryDot]
      grind

theorem ternary_dot_append (ws vs : List Rat) (xs ys : List Int)
    (hlen : ws.length=xs.length) :
    ternaryDot (ws++vs) (xs++ys) = ternaryDot ws xs + ternaryDot vs ys := by
  induction ws generalizing xs with
  | nil =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst xs
    simp only [List.nil_append,ternaryDot]
    grind
  | cons w ws ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have ht : ws.length=xs.length := by simpa using hlen
      simp only [List.cons_append,ternaryDot,ih xs ht]
      grind

theorem ternary_dot_neg (ws : List Rat) (xs : List Int) :
    ternaryDot ws (xs.map Int.neg) = -ternaryDot ws xs := by
  induction ws generalizing xs with
  | nil => simp [ternaryDot]
  | cons w ws ih =>
    cases xs with
    | nil => simp [ternaryDot]
    | cons x xs => simp [ternaryDot,ih]; grind

def bilinearWeights (cs hs : List Rat) : List Rat :=
  (tensorWeights cs hs).map Rat.abs ++ (tensorWeights cs hs).map Rat.abs

def bilinearRow (cs hs : List Rat) (previous current : List Bool) : List Int :=
  signAdjustedVector (tensorWeights cs hs) (tensorBits previous current) ++
    (signAdjustedVector (tensorWeights cs hs) (tensorBits current previous)).map Int.neg

theorem bilinear_weights_length (cs hs : List Rat) (M : Nat)
    (hc : cs.length=M) (hh : hs.length=M) :
    (bilinearWeights cs hs).length = 2*M*M := by
  simp only [bilinearWeights,List.length_append,List.length_map,tensor_weights_length,hc,hh]
  rw [Nat.mul_assoc,Nat.two_mul]

theorem bilinear_weights_nonnegative (cs hs : List Rat) :
    ∀ w ∈ bilinearWeights cs hs, 0≤w := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw <;>
    exact absolute_weights_nonnegative _ w hw

theorem bilinear_row_length (cs hs : List Rat) (previous current : List Bool)
    (M : Nat) (hc : cs.length=M) (hh : hs.length=M)
    (hp : previous.length=M) (hx : current.length=M) :
    (bilinearRow cs hs previous current).length=2*M*M := by
  have hfirst : (tensorWeights cs hs).length=(tensorBits previous current).length := by
    rw [tensor_weights_length,tensor_bits_length,hc,hh,hp,hx]
  have hsecond : (tensorWeights cs hs).length=(tensorBits current previous).length := by
    rw [tensor_weights_length,tensor_bits_length,hc,hh,hp,hx]
  simp only [bilinearRow,List.length_append,List.length_map,
    sign_adjusted_vector_length _ _ hfirst,sign_adjusted_vector_length _ _ hsecond]
  rw [tensor_bits_length,tensor_bits_length,hp,hx,Nat.mul_assoc,Nat.two_mul]

theorem bilinear_row_ternary (cs hs : List Rat) (previous current : List Bool) :
    ∀ z ∈ bilinearRow cs hs previous current, z.natAbs≤1 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · rcases sign_adjusted_vector_ternary _ _ z hz with rfl | rfl | rfl <;> decide
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    rcases sign_adjusted_vector_ternary _ _ v hv with rfl | rfl | rfl <;> decide

theorem bilinear_dot_identity (cs hs : List Rat) (previous current : List Bool)
    (hc : cs.length=previous.length) (hh : hs.length=current.length)
    (hp : previous.length=current.length) :
    ternaryDot (bilinearWeights cs hs) (bilinearRow cs hs previous current) =
      rationalBinaryDot cs previous*rationalBinaryDot hs current -
        rationalBinaryDot cs current*rationalBinaryDot hs previous := by
  have hl : (tensorWeights cs hs).length=(tensorBits previous current).length := by
    rw [tensor_weights_length,tensor_bits_length,hc,hh]
  have hlength : ((tensorWeights cs hs).map Rat.abs).length=
      (signAdjustedVector (tensorWeights cs hs) (tensorBits previous current)).length := by
    rw [List.length_map,sign_adjusted_vector_length _ _ hl]
    exact hl
  rw [bilinearWeights,bilinearRow,ternary_dot_append _ _ _ _ hlength,
    ternary_dot_neg,sign_adjusted_dot_identity,sign_adjusted_dot_identity,
    tensor_dot _ _ _ _ hc hh,
    tensor_dot _ _ _ _ (hc.trans hp) (hh.trans hp.symm)]
  grind

theorem rational_binary_dot_int_cast (cs : List Int) (bits : List Bool) :
    rationalBinaryDot (cs.map (fun (c : Int) => (c : Rat))) bits = (binaryDot cs bits : Rat) := by
  induction cs generalizing bits with
  | nil => simp [rationalBinaryDot,binaryDot]
  | cons c cs ih =>
    cases bits with
    | nil => simp [rationalBinaryDot,binaryDot]
    | cons b bs =>
      cases b <;> simp [rationalBinaryDot,binaryDot,binaryCoordinateValue,ih] <;> grind

end WYZ
end Paper2
