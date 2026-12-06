import Paper2Math.WYZRealTernary
import Mathlib.Tactic.Ring

/-! The WYZ fixed bilinear lift with arbitrary real coefficients. -/
noncomputable section
namespace Paper2Math.WYZReal

def realBinaryDot : List ℝ → List Bool → ℝ
  | a::as,b::bs => (if b then a else 0)+realBinaryDot as bs
  | _,_ => 0

def realSignAdjustedBit (w : ℝ) (b : Bool) : Int :=
  if b then (if w<0 then -1 else 1) else 0

def realSignAdjustedVector : List ℝ → List Bool → List Int
  | w::ws,b::bs => realSignAdjustedBit w b :: realSignAdjustedVector ws bs
  | _,_ => []

theorem real_sign_adjusted_bit_product (w : ℝ) (b : Bool) :
    |w| *(realSignAdjustedBit w b : ℝ)=(if b then w else 0) := by
  cases b with
  | false => simp [realSignAdjustedBit]
  | true =>
    by_cases hw : w<0
    · simp [realSignAdjustedBit,hw,abs_of_neg hw]
    · simp [realSignAdjustedBit,hw,abs_of_nonneg (le_of_not_gt hw)]

theorem real_sign_adjusted_dot (ws : List ℝ) (bits : List Bool) :
    realTernaryDot (ws.map abs) (realSignAdjustedVector ws bits)=realBinaryDot ws bits := by
  induction ws generalizing bits with
  | nil => simp [realSignAdjustedVector,realTernaryDot,realBinaryDot]
  | cons w ws ih =>
    cases bits with
    | nil => simp [realSignAdjustedVector,realTernaryDot,realBinaryDot]
    | cons b bs =>
      simp only [List.map_cons,realSignAdjustedVector,realTernaryDot,
        real_sign_adjusted_bit_product,ih,realBinaryDot]

theorem real_sign_adjusted_length (ws : List ℝ) (bits : List Bool)
    (he : ws.length=bits.length) : (realSignAdjustedVector ws bits).length=bits.length := by
  induction ws generalizing bits with
  | nil =>
    have hb : bits=[] := List.eq_nil_of_length_eq_zero (by simpa using he.symm)
    subst bits
    rfl
  | cons w ws ih =>
    cases bits with
    | nil => simp at he
    | cons b bs =>
      have ht : ws.length=bs.length := by simpa using he
      simp [realSignAdjustedVector,ih bs ht]

theorem real_sign_adjusted_ternary (ws : List ℝ) (bits : List Bool) :
    ∀ z∈realSignAdjustedVector ws bits,z=-1 ∨ z=0 ∨ z=1 := by
  induction ws generalizing bits with
  | nil => simp [realSignAdjustedVector]
  | cons w ws ih =>
    cases bits with
    | nil => simp [realSignAdjustedVector]
    | cons b bs =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | ht
      · cases b <;> by_cases hw : w<0 <;> simp [realSignAdjustedBit,hw]
      · exact ih bs z ht

def realTensorWeights (cs hs : List ℝ) : List ℝ :=
  cs.flatMap (fun c => hs.map (fun h => c*h))

def realTensorBits (xs ys : List Bool) : List Bool :=
  xs.flatMap (fun x => ys.map (fun y => x && y))

theorem real_tensor_weights_length (cs hs : List ℝ) :
    (realTensorWeights cs hs).length=cs.length*hs.length := by
  induction cs with
  | nil => simp [realTensorWeights]
  | cons c cs ih =>
    change (hs.map (fun h => c*h)++realTensorWeights cs hs).length=_
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

theorem real_tensor_bits_length (xs ys : List Bool) :
    (realTensorBits xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [realTensorBits]
  | cons x xs ih =>
    change (ys.map (fun y => x && y)++realTensorBits xs ys).length=_
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

theorem real_binary_dot_append (ws vs : List ℝ) (xs ys : List Bool)
    (he : ws.length=xs.length) :
    realBinaryDot (ws++vs) (xs++ys)=realBinaryDot ws xs+realBinaryDot vs ys := by
  induction ws generalizing xs with
  | nil =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using he.symm)
    subst xs
    simp [realBinaryDot]
  | cons w ws ih =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      have ht : ws.length=xs.length := by simpa using he
      simp only [List.cons_append,realBinaryDot,ih xs ht]
      ring

theorem real_tensor_row_dot (c : ℝ) (hs : List ℝ) (x : Bool) (ys : List Bool) :
    realBinaryDot (hs.map (fun h => c*h)) (ys.map (fun y => x && y))=
      (if x then c else 0)*realBinaryDot hs ys := by
  induction hs generalizing ys with
  | nil => simp [realBinaryDot]
  | cons h hs ih =>
    cases ys with
    | nil => simp [realBinaryDot]
    | cons y ys =>
      have ht := ih ys
      cases x <;> cases y <;> simp_all [realBinaryDot]
      ring

theorem real_tensor_dot (cs hs : List ℝ) (xs ys : List Bool)
    (hc : cs.length=xs.length) (hh : hs.length=ys.length) :
    realBinaryDot (realTensorWeights cs hs) (realTensorBits xs ys)=
      realBinaryDot cs xs*realBinaryDot hs ys := by
  induction cs generalizing xs with
  | nil =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using hc.symm)
    subst xs
    simp [realTensorWeights,realTensorBits,realBinaryDot]
  | cons c cs ih =>
    cases xs with
    | nil => simp at hc
    | cons x xs =>
      have ht : cs.length=xs.length := by simpa using hc
      simp only [realTensorWeights,realTensorBits,List.flatMap_cons]
      rw [real_binary_dot_append _ _ _ _ (by simpa using hh),real_tensor_row_dot]
      change (if x then c else 0)*realBinaryDot hs ys+
        realBinaryDot (realTensorWeights cs hs) (realTensorBits xs ys)=_
      rw [ih xs ht]
      simp only [realBinaryDot]
      ring

theorem real_ternary_dot_append (ws vs : List ℝ) (xs ys : List Int)
    (he : ws.length=xs.length) :
    realTernaryDot (ws++vs) (xs++ys)=realTernaryDot ws xs+realTernaryDot vs ys := by
  induction ws generalizing xs with
  | nil =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using he.symm)
    subst xs
    simp [realTernaryDot]
  | cons w ws ih =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      have ht : ws.length=xs.length := by simpa using he
      simp only [List.cons_append,realTernaryDot,ih xs ht]
      ring

theorem real_ternary_dot_neg (ws : List ℝ) (xs : List Int) :
    realTernaryDot ws (xs.map Int.neg) = -realTernaryDot ws xs := by
  induction ws generalizing xs with
  | nil => simp [realTernaryDot]
  | cons w ws ih =>
    cases xs with
    | nil => simp [realTernaryDot]
    | cons x xs =>
      simp only [List.map_cons,realTernaryDot,ih]
      change w*((-x : Int) : ℝ)-realTernaryDot ws xs = _
      push_cast
      ring

def realBilinearWeights (cs hs : List ℝ) : List ℝ :=
  (realTensorWeights cs hs).map abs ++ (realTensorWeights cs hs).map abs

def realBilinearRow (cs hs : List ℝ) (previous current : List Bool) : List Int :=
  realSignAdjustedVector (realTensorWeights cs hs) (realTensorBits previous current) ++
    (realSignAdjustedVector (realTensorWeights cs hs) (realTensorBits current previous)).map Int.neg

theorem real_bilinear_weights_length (cs hs : List ℝ) (M : Nat)
    (hc : cs.length=M) (hh : hs.length=M) :
    (realBilinearWeights cs hs).length=2*M*M := by
  simp only [realBilinearWeights,List.length_append,List.length_map,real_tensor_weights_length,hc,hh]
  rw [Nat.mul_assoc,Nat.two_mul]

theorem real_bilinear_weights_nonnegative (cs hs : List ℝ) :
    ∀ w∈realBilinearWeights cs hs,0≤w := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw <;>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw <;> exact abs_nonneg v

theorem real_bilinear_row_length (cs hs : List ℝ) (previous current : List Bool)
    (M : Nat) (hc : cs.length=M) (hh : hs.length=M)
    (hp : previous.length=M) (hx : current.length=M) :
    (realBilinearRow cs hs previous current).length=2*M*M := by
  have hfirst : (realTensorWeights cs hs).length=(realTensorBits previous current).length := by
    rw [real_tensor_weights_length,real_tensor_bits_length,hc,hh,hp,hx]
  have hsecond : (realTensorWeights cs hs).length=(realTensorBits current previous).length := by
    rw [real_tensor_weights_length,real_tensor_bits_length,hc,hh,hp,hx]
  simp only [realBilinearRow,List.length_append,List.length_map,
    real_sign_adjusted_length _ _ hfirst,real_sign_adjusted_length _ _ hsecond]
  rw [real_tensor_bits_length,real_tensor_bits_length,hp,hx,Nat.mul_assoc,Nat.two_mul]

theorem real_bilinear_row_ternary (cs hs : List ℝ) (previous current : List Bool) :
    ∀ z∈realBilinearRow cs hs previous current,z.natAbs≤1 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · rcases real_sign_adjusted_ternary _ _ z hz with rfl | rfl | rfl <;> decide
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    rcases real_sign_adjusted_ternary _ _ v hv with rfl | rfl | rfl <;> decide

theorem real_bilinear_dot_identity (cs hs : List ℝ) (previous current : List Bool)
    (hc : cs.length=previous.length) (hh : hs.length=current.length)
    (hp : previous.length=current.length) :
    realTernaryDot (realBilinearWeights cs hs) (realBilinearRow cs hs previous current)=
      realBinaryDot cs previous*realBinaryDot hs current-
        realBinaryDot cs current*realBinaryDot hs previous := by
  have hl : (realTensorWeights cs hs).length=(realTensorBits previous current).length := by
    rw [real_tensor_weights_length,real_tensor_bits_length,hc,hh]
  have hlength : ((realTensorWeights cs hs).map abs).length=
      (realSignAdjustedVector (realTensorWeights cs hs) (realTensorBits previous current)).length := by
    rw [List.length_map,real_sign_adjusted_length _ _ hl]
    exact hl
  rw [realBilinearWeights,realBilinearRow,real_ternary_dot_append _ _ _ _ hlength,
    real_ternary_dot_neg,real_sign_adjusted_dot,real_sign_adjusted_dot,
    real_tensor_dot _ _ _ _ hc hh,
    real_tensor_dot _ _ _ _ (hc.trans hp) (hh.trans hp.symm)]
  ring

theorem real_binary_dot_neg (ws : List ℝ) (bits : List Bool) :
    realBinaryDot (ws.map Neg.neg) bits = -realBinaryDot ws bits := by
  induction ws generalizing bits with
  | nil => simp [realBinaryDot]
  | cons w ws ih =>
    cases bits with
    | nil => simp [realBinaryDot]
    | cons b bs =>
      cases b <;> simp [realBinaryDot,ih]
      ring

end Paper2Math.WYZReal
