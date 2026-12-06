import Paper2Math.OrdinaryMatching
import Paper2.TutteSubdivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Concrete incidence/slot graph: every original edge has two private incidence
vertices and a middle edge. Original vertex v has f(v) separate slots. -/
noncomputable section
open scoped BigOperators
open OAI.MatchingEntropy
namespace Paper2Math.Capacitated
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

abbrev Vertex (f : V → ℕ) := (Σ v, Fin (f v)) ⊕ (E × Bool)
abbrev LeftArm (G : LooplessGraph V E) (f : V → ℕ) := Σ e, Fin (f (G.left e))
abbrev RightArm (G : LooplessGraph V E) (f : V → ℕ) := Σ e, Fin (f (G.right e))
abbrev Edge (G : LooplessGraph V E) (f : V → ℕ) := LeftArm G f ⊕ (E ⊕ RightArm G f)

def graph (G : LooplessGraph V E) (f : V → ℕ) : LooplessGraph (Vertex (E:=E) f) (Edge G f) where
  left
    | .inl ⟨e,i⟩ => .inl ⟨G.left e,i⟩
    | .inr (.inl e) => .inr (e,false)
    | .inr (.inr ⟨e,_⟩) => .inr (e,true)
  right
    | .inl ⟨e,_⟩ => .inr (e,false)
    | .inr (.inl e) => .inr (e,true)
    | .inr (.inr ⟨e,i⟩) => .inl ⟨G.right e,i⟩
  loopless e := by
    rcases e with ⟨e,i⟩ | (e | ⟨e,i⟩) <;> simp

def weight (G : LooplessGraph V E) (f : V → ℕ) (x : E → ℝ) : Edge G f → ℝ
  | .inl ⟨e,_⟩ => x e / f (G.left e)
  | .inr (.inl e) => 1-x e
  | .inr (.inr ⟨e,_⟩) => x e / f (G.right e)

def slots (f : V → ℕ) (v : V) : Finset (Vertex (E:=E) f) :=
  Finset.univ.image fun i : Fin (f v) => Sum.inl (Sigma.mk v i)

omit [Fintype V] [Fintype E] in
@[simp] theorem mem_slots (f : V → ℕ) (v : V) (z : Vertex (E:=E) f) :
    z ∈ slots f v ↔ ∃ i : Fin (f v), z=Sum.inl ⟨v,i⟩ := by
  simp [slots,eq_comm]

omit [Fintype V] [Fintype E] in
@[simp] theorem card_slots (f : V → ℕ) (v : V) : (slots (E:=E) f v).card=f v := by
  rw [slots,Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2

def selectedSlots (f : V → ℕ) (S : Finset (Vertex (E:=E) f)) (v : V) : Finset (Fin (f v)) :=
  Finset.univ.filter fun i => Sum.inl ⟨v,i⟩ ∈ S

def slotCount (f : V → ℕ) (S : Finset (Vertex (E:=E) f)) (v : V) : ℕ :=
  (selectedSlots f S v).card

omit [Fintype V] [Fintype E] in
theorem slot_count_le (f : V → ℕ) (S : Finset (Vertex (E:=E) f)) (v : V) :
    slotCount f S v≤f v := by
  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)

omit [Fintype V] [Fintype E] in
@[simp] theorem selected_slots_mem (f : V → ℕ) (S : Finset (Vertex (E:=E) f))
    (v : V) (i : Fin (f v)) : i ∈ selectedSlots f S v ↔ Sum.inl ⟨v,i⟩ ∈ S := by
  simp [selectedSlots]

omit [Fintype V] [Fintype E] in
private theorem sum_selected_slots (f : V → ℕ) (S : Finset (Vertex (E:=E) f))
    (v : V) (x : ℝ) :
    (∑ i : Fin (f v), if Sum.inl ⟨v,i⟩∈S then x else 0)=(slotCount f S v:ℝ)*x := by
  rw [← Finset.sum_filter]
  simp [slotCount,selectedSlots]

/- Exact induced mass grouped by each edge's two arms and middle edge. -/
omit [Fintype V] in
theorem internal_mass_formula (G : LooplessGraph V E) (f : V → ℕ) (x : E → ℝ)
    (S : Finset (Vertex (E:=E) f)) :
    Ordinary.internalMass (graph G f) (weight G f x) S =
      ∑ e, ((if Sum.inr (e,false) ∈ S then (slotCount f S (G.left e) : ℝ)*(x e/f (G.left e)) else 0) +
        (if Sum.inr (e,false) ∈ S ∧ Sum.inr (e,true) ∈ S then 1-x e else 0) +
        (if Sum.inr (e,true) ∈ S then (slotCount f S (G.right e) : ℝ)*(x e/f (G.right e)) else 0)) := by
  unfold Ordinary.internalMass
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [graph,weight]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : Sum.inr (e,false) ∈ S <;> by_cases hr : Sum.inr (e,true) ∈ S <;>
    simp only [hl,hr,and_true,and_false,false_and,true_and,ite_true,ite_false,Finset.sum_const_zero]
  all_goals try simp only [sum_selected_slots]
  all_goals ring

/- Literal shore cardinality separates selected slots from incidence vertices. -/
theorem shore_card_formula (f : V → ℕ) (S : Finset (Vertex (E:=E) f)) :
    S.card = (∑ v, slotCount f S v) +
      ∑ e, ((if Sum.inr (e,false) ∈ S then 1 else 0)+(if Sum.inr (e,true) ∈ S then 1 else 0)) := by
  have hS : (Finset.univ.filter fun z => z∈S)=S := by ext; simp
  conv_lhs => rw [← hS,Finset.card_filter,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,slotCount,selectedSlots,Finset.card_filter]
  simp only [Finset.sum_add_distrib]
  omega

/- Rounding a partial clone block gains the entire odd-set half-unit. -/
theorem partial_block_rounding (a b r : ℕ) (M z : ℝ) (ha : 1≤a) (hab : a<b)
    (hz0 : 0≤z) (hz1 : z≤1) (hbound : 2*M+(b:ℝ)*z≤r) :
    2*(M+(a:ℝ)*z)≤(r+a:ℕ)-1 := by
  have hb : (a:ℝ)+1≤b := by exact_mod_cast hab
  have ha' : (1:ℝ)≤a := by exact_mod_cast ha
  simp only [Nat.cast_add]
  by_cases h : (2:ℝ)*a≤b
  · have hm : ((2:ℝ)*a-b)*z≤0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hz0
    nlinarith
  · have hm : ((2:ℝ)*a-b)*z≤(2:ℝ)*a-b := mul_le_of_le_one_right (by linarith) hz1
    nlinarith

omit [Fintype V] [DecidableEq E] in
private theorem sum_sigma_slot (f : V → ℕ) (g : E → V) (w : E → ℝ) (v : V) (i : Fin (f v)) :
    (∑ e, ∑ j : Fin (f (g e)), if (Sigma.mk (g e) j : Σ v, Fin (f v))=⟨v,i⟩ then w e else 0) =
      ∑ e, if g e=v then w e else 0 := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : g e=v
  · subst v
    simp
  · have hh (j : Fin (f (g e))) : (Sigma.mk (g e) j : Σ v, Fin (f v))≠⟨v,i⟩ := by
      intro he
      exact h (congrArg Sigma.fst he)
    simp [h,hh]

/- Every slot receives exactly its proportional share of the original degree. -/
omit [Fintype V] in
theorem slot_degree (G : LooplessGraph V E) (f : V → ℕ) (x : E → ℝ)
    (v : V) (i : Fin (f v)) :
    (graph G f).degree (weight G f x) (.inl ⟨v,i⟩)=G.degree x v/f v := by
  unfold LooplessGraph.degree
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [LooplessGraph.Incident,graph,weight,Sum.inl.injEq,Sum.inr_ne_inl,false_or,or_false,
    ↓reduceIte,Finset.sum_const_zero,zero_add]
  rw [sum_sigma_slot,sum_sigma_slot,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : G.left e=v <;> by_cases hr : G.right e=v
  · exact (G.loopless e (hl.trans hr.symm)).elim
  all_goals simp [hl,hr]

/- The private incidence vertices have fractional degree exactly one. -/
omit [Fintype V] in
theorem incidence_degree (G : LooplessGraph V E) (f : V → ℕ) (hf : ∀v,0<f v)
    (x : E → ℝ) (e : E) (b : Bool) :
    (graph G f).degree (weight G f x) (.inr (e,b))=1 := by
  have hfl : (f (G.left e):ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (hf (G.left e)))
  have hfr : (f (G.right e):ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (hf (G.right e)))
  unfold LooplessGraph.degree
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [LooplessGraph.Incident,graph,weight,Sum.inr.injEq,Sum.inl_ne_inr,false_or,or_false,
    Prod.mk.injEq]
  cases b <;> simp <;> field_simp [hfl,hfr] <;> ring

/- Nonnegative weights on all actual gadget edges. -/
omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem weight_nonnegative (G : LooplessGraph V E) (f : V → ℕ) (x : E → ℝ)
    (hx : ∀e,0≤x e ∧ x e≤1) (e : Edge G f) : 0≤weight G f x e := by
  rcases e with ⟨e,i⟩ | (e | ⟨e,i⟩)
  · exact div_nonneg (hx e).1 (Nat.cast_nonneg _)
  · exact sub_nonneg.mpr (hx e).2
  · exact div_nonneg (hx e).1 (Nat.cast_nonneg _)

/- All ordinary-matching vertex degree constraints of the concrete graph. -/
omit [Fintype V] in
theorem degree_le_one (G : LooplessGraph V E) (f : V → ℕ) (hf : ∀v,0<f v)
    (x : E → ℝ) (hx : ∀v,G.degree x v≤f v) (v : Vertex (E:=E) f) :
    (graph G f).degree (weight G f x) v≤1 := by
  rcases v with ⟨v,i⟩ | ⟨e,b⟩
  · rw [slot_degree]
    exact (div_le_one (by exact_mod_cast hf v)).mpr (hx v)
  · rw [incidence_degree G f hf]


/- Mass between disjoint vertex sets. -/
def crossMass (G : LooplessGraph V E) (x : E → ℝ) (R B : Finset V) : ℝ :=
  ∑ e, if (G.left e∈R ∧ G.right e∈B) ∨ (G.left e∈B ∧ G.right e∈R) then x e else 0

/- The two internal incidences and the incidences into a disjoint block are
all counted among the degrees of R. -/
omit [Fintype V] [DecidableEq E] in
theorem internal_cross_le_card (G : LooplessGraph V E) (x : E → ℝ)
    (hx : ∀e,0≤x e) (hd : ∀v,G.degree x v≤1) (R B : Finset V) (hRB : Disjoint R B) :
    2*Ordinary.internalMass G x R+crossMass G x R B≤R.card := by
  have hsum : 2*Ordinary.internalMass G x R+crossMass G x R B≤∑v∈R,G.degree x v := by
    rw [Ordinary.sum_degree]
    unfold Ordinary.internalMass crossMass
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    have hL : ¬(G.left e∈R ∧ G.left e∈B) := by
      intro h; exact Finset.disjoint_left.mp hRB h.1 h.2
    have hR : ¬(G.right e∈R ∧ G.right e∈B) := by
      intro h; exact Finset.disjoint_left.mp hRB h.1 h.2
    by_cases hlr : G.left e∈R <;> by_cases hlb : G.left e∈B <;>
      by_cases hrr : G.right e∈R <;> by_cases hrb : G.right e∈B <;>
      simp_all
    all_goals linarith [hx e]
  have hdeg : (∑v∈R,G.degree x v)≤R.card := by
    calc (∑v∈R,G.degree x v)≤∑_v∈R,(1:ℝ) := Finset.sum_le_sum (fun v _ => hd v)
         _ = R.card := by simp
  exact hsum.trans hdeg

/- The weight contributed by one slot at v to the selected incidence vertices. -/
def oneSlotMass (G : LooplessGraph V E) (f : V → ℕ) (x : E → ℝ)
    (S : Finset (Vertex (E:=E) f)) (v : V) : ℝ :=
  ∑ e, ((if G.left e=v ∧ Sum.inr (e,false)∈S then x e/f v else 0) +
        (if G.right e=v ∧ Sum.inr (e,true)∈S then x e/f v else 0))

/- A slot's selected incidence mass is nonnegative. -/
omit [Fintype V] in
theorem one_slot_mass_nonnegative (G : LooplessGraph V E) (f : V → ℕ) (x : E → ℝ)
    (hx : ∀e,0≤x e) (S : Finset (Vertex (E:=E) f)) (v : V) :
    0≤oneSlotMass G f x S v := by
  apply Finset.sum_nonneg
  intro e _
  apply add_nonneg <;> split
  all_goals first | exact div_nonneg (hx e) (Nat.cast_nonneg _) | exact le_refl _

/- A slot's selected incidence mass is at most its complete degree share. -/
omit [Fintype V] in
theorem one_slot_mass_le_degree (G : LooplessGraph V E) (f : V → ℕ) (x : E → ℝ)
    (hx : ∀e,0≤x e) (S : Finset (Vertex (E:=E) f)) (v : V) :
    oneSlotMass G f x S v≤G.degree x v/f v := by
  unfold oneSlotMass LooplessGraph.degree
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro e _
  have hn := div_nonneg (hx e) (Nat.cast_nonneg (f v) : (0:ℝ)≤f v)
  by_cases hl : G.left e=v <;> by_cases hr : G.right e=v
  · exact (G.loopless e (hl.trans hr.symm)).elim
  all_goals
    by_cases hL : Sum.inr (e,false)∈S <;> by_cases hR : Sum.inr (e,true)∈S <;>
      simp [LooplessGraph.Incident,hl,hr,hL,hR,hn]

omit [Fintype V] [Fintype E] in
@[simp] theorem incidence_not_in_slots (f : V → ℕ) (v : V) (e : E) (b : Bool) :
    (Sum.inr (e,b) : Vertex f)∉slots f v := by simp

/- Removing a block leaves every other slot count unchanged. -/
omit [Fintype V] [Fintype E] in
theorem slot_count_remove (f : V → ℕ) (S : Finset (Vertex (E:=E) f)) (v w : V) :
    slotCount f (S\slots f v) w = if w=v then 0 else slotCount f S w := by
  by_cases h : w=v
  · subst w
    simp [slotCount,selectedSlots]
  · unfold slotCount selectedSlots
    have hh (i : Fin (f w)) : (Sum.inl ⟨w,i⟩ : Vertex (E:=E) f)∉slots f v := by
      simp only [mem_slots]
      rintro ⟨j,hj⟩
      exact h (congrArg Sigma.fst (Sum.inl.inj hj))
    simp [h,hh]

/- Selected slots at v are the exact intersection of S with the full block. -/
omit [Fintype V] [Fintype E] in
theorem slot_count_inter (f : V → ℕ) (S : Finset (Vertex (E:=E) f)) (v : V) :
    (S∩slots f v).card=slotCount f S v := by
  have he : S∩slots f v=(selectedSlots f S v).image (fun i => Sum.inl (Sigma.mk v i)) := by
    ext z
    simp only [Finset.mem_inter,mem_slots,Finset.mem_image,selected_slots_mem]
    constructor
    · rintro ⟨hS,⟨i,rfl⟩⟩
      exact ⟨i,hS,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hi,⟨i,rfl⟩⟩
  rw [he,Finset.card_image_of_injective _ (fun i j h =>
    eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)]
  rfl

/- Cardinality after removing one slot block. -/
omit [Fintype V] [Fintype E] in
theorem card_remove_slots (f : V → ℕ) (S : Finset (Vertex (E:=E) f)) (v : V) :
    S.card=(S\slots f v).card+slotCount f S v := by
  rw [← slot_count_inter]
  exact (Finset.card_sdiff_add_card_inter S (slots f v)).symm


omit [Fintype V] [Fintype E] in
@[simp] theorem slot_mem_slots_iff (f : V → ℕ) (v w : V) (i : Fin (f w)) :
    (Sum.inl ⟨w,i⟩ : Vertex (E:=E) f)∈slots f v ↔ w=v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (mem_slots f v _).mp h
    exact congrArg Sigma.fst (Sum.inl.inj hj)
  · intro h
    subst w
    exact (mem_slots f v _).mpr ⟨i,rfl⟩

/- All arms from a full slot block contribute f(v) identical shares. -/
omit [Fintype V] in
theorem cross_remove_slots (G : LooplessGraph V E) (f : V → ℕ) (x : E → ℝ)
    (S : Finset (Vertex (E:=E) f)) (v : V) :
    crossMass (graph G f) (weight G f x) (S\slots f v) (slots f v)=
      (f v:ℝ)*oneSlotMass G f x S v := by
  unfold crossMass
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [graph,weight,slot_mem_slots_iff,incidence_not_in_slots,
    Finset.mem_sdiff,not_false_eq_true,and_true,and_false,false_and,or_false,false_or,
    ↓reduceIte,Finset.sum_const_zero,zero_add]
  simp only [Finset.sum_ite_irrel,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold oneSlotMass
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : G.left e=v <;> by_cases hr : G.right e=v <;>
    by_cases hL : Sum.inr (e,false)∈S <;> by_cases hR : Sum.inr (e,true)∈S <;>
    simp [hl,hr,hL,hR]
  all_goals ring

/- Removing k slots subtracts exactly k equal selected-incidence contributions. -/
omit [Fintype V] in
theorem internal_remove_slots (G : LooplessGraph V E) (f : V → ℕ) (x : E → ℝ)
    (S : Finset (Vertex (E:=E) f)) (v : V) :
    Ordinary.internalMass (graph G f) (weight G f x) S=
      Ordinary.internalMass (graph G f) (weight G f x) (S\slots f v)+
        (slotCount f S v:ℝ)*oneSlotMass G f x S v := by
  rw [internal_mass_formula,internal_mass_formula]
  simp only [Finset.mem_sdiff,incidence_not_in_slots,not_false_eq_true,and_true,slot_count_remove]
  unfold oneSlotMass
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : G.left e=v <;> by_cases hr : G.right e=v <;>
    by_cases hL : Sum.inr (e,false)∈S <;> by_cases hR : Sum.inr (e,true)∈S <;>
    simp [hl,hr,hL,hR] <;> ring

/- Any shore that partially selects one original slot block satisfies the
strict odd-set bound using degree constraints alone. -/
omit [Fintype V] in
theorem partial_shore_floor (G : LooplessGraph V E) (f : V → ℕ) (hf : ∀v,0<f v)
    (x : E → ℝ) (hx : ∀e,0≤x e ∧ x e≤1) (hd : ∀v,G.degree x v≤f v)
    (S : Finset (Vertex (E:=E) f)) (v : V)
    (hpos : 0<slotCount f S v) (hproper : slotCount f S v<f v) :
    Ordinary.internalMass (graph G f) (weight G f x) S≤(S.card/2:ℕ) := by
  let R := S\slots f v
  have hz0 := one_slot_mass_nonnegative G f x (fun e => (hx e).1) S v
  have hz1 : oneSlotMass G f x S v≤1 :=
    (one_slot_mass_le_degree G f x (fun e => (hx e).1) S v).trans
      ((div_le_one (by exact_mod_cast hf v)).mpr (hd v))
  have hb := internal_cross_le_card (graph G f) (weight G f x)
    (weight_nonnegative G f x hx) (degree_le_one G f hf x hd) R (slots f v)
      (by
        rw [Finset.disjoint_left]
        intro z hz hb
        exact (Finset.mem_sdiff.mp hz).2 hb)
  rw [cross_remove_slots] at hb
  have hround := partial_block_rounding (slotCount f S v) (f v) R.card
    (Ordinary.internalMass (graph G f) (weight G f x) R) (oneSlotMass G f x S v)
    hpos hproper hz0 hz1 hb
  rw [← internal_remove_slots] at hround
  have hc : S.card=R.card+slotCount f S v := card_remove_slots f S v
  have hnat : S.card≤2*(S.card/2)+1 := by omega
  have hcast : (S.card:ℝ)≤2*(S.card/2:ℕ)+1 := by exact_mod_cast hnat
  rw [← hc] at hround
  linarith

end Paper2Math.Capacitated
