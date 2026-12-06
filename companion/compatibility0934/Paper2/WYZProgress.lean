import Paper2.FractionalIteration

/-! Standard Newton progress after clearing consecutive positive denominators.
Its two-step halving follows from exact minimization, with arbitrary ties.
This avoids an extra subsequence selection in WYZ's determinant argument. -/
namespace Paper2
namespace WYZ

def progress (c h : α → Rat) (previous current : α) : Rat :=
  c previous*h current-c current*h previous

theorem progress_positive (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h) (x y : α) (hx : x∈D)
    (hy : Fractional.Nonterminal D c h (Fractional.ratio c h x) y) :
    0<progress c h x y := by
  have hh := hp x hx
  have hm := Fractional.ratio_mul c h x hh
  have hn : 0<Fractional.ratio c h x*h y-c y := by
    have he := hy.2
    unfold Fractional.residual at he
    grind
  have hb := Rat.mul_pos hn hh
  have he : (Fractional.ratio c h x*h y-c y)*h x = c x*h y-c y*h x := by
    grind
  rw [he] at hb
  exact hb

theorem progress_step_inequality (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h) (x y z : α) (hx : x∈D)
    (hy : Fractional.Minimizes D c h (Fractional.ratio c h x) y) (hz : z∈D) :
    progress c h y z*h x ≤ progress c h x y*(h y-h z) := by
  have hhx := hp x hx
  have hhy := hp y hy.1
  have hm := Fractional.ratio_mul c h x hhx
  have ha := hy.2 z hz
  have hb := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hhx)
  have hc := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt hhy)
  unfold Fractional.residual at hc
  have hl : (c y-Fractional.ratio c h x*h y)*h x*h y =
      c y*h x*h y-c x*h y*h y := by grind
  have hr : (c z-Fractional.ratio c h x*h z)*h x*h y =
      c z*h x*h y-c x*h z*h y := by grind
  rw [hl,hr] at hc
  have hd : 0 ≤ (c z*h x*h y-c x*h z*h y)-(c y*h x*h y-c x*h y*h y) := by grind
  have he : progress c h x y*(h y-h z)-progress c h y z*h x =
      (c z*h x*h y-c x*h z*h y)-(c y*h x*h y-c x*h y*h y) := by
    unfold progress
    grind
  rw [← he] at hd
  grind

theorem progress_monotone_algebra (a b p q r : Rat)
    (ha : 0≤a) (hp : 0<p) (hqp : q≤p) (hr : 0≤r)
    (hstep : b*p≤a*(q-r)) : b≤a := by
  have hqr : q-r≤p := by grind
  have hm := Rat.mul_le_mul_of_nonneg_left hqr ha
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans hstep hm) hp

theorem two_step_halving_algebra (a b d p q r s : Rat)
    (ha : 0≤a) (hb : 0≤b) (hp : 0<p) (hq : 0<q)
    (hr : 0<r) (hs : 0≤s) (hqp : q≤p) (hrq : r≤q)
    (hfirst : b*p≤a*(q-r)) (hsecond : d*q≤b*(r-s)) : 2*d≤a := by
  have hba := progress_monotone_algebra a b p q r ha hp hqp (Rat.le_of_lt hr) hfirst
  have hdb := progress_monotone_algebra b d q r s hb hq hrq hs hsecond
  by_cases hsplit : q≤2*r
  · have hg : 2*(q-r)≤p := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hg ha
    have hm' := Rat.mul_le_mul_of_nonneg_left hfirst (by decide : (0:Rat)≤2)
    have hhalf : 2*b≤a := by
      apply Rat.le_of_mul_le_mul_right (c:=p) _ hp
      grind
    have ht := Rat.mul_le_mul_of_nonneg_left hdb (by decide : (0:Rat)≤2)
    exact Rat.le_trans ht hhalf
  · have hg : 2*(r-s)≤q := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hg hb
    have hm' := Rat.mul_le_mul_of_nonneg_left hsecond (by decide : (0:Rat)≤2)
    have hhalf : 2*d≤b := by
      apply Rat.le_of_mul_le_mul_right (c:=q) _ hq
      grind
    exact Rat.le_trans hhalf hba

theorem standard_progress_two_step_halves (D : List α) (c h : α → Rat)
    (hp : Fractional.PositiveDenominators D h) (δ : Rat) (x y z w : α)
    (hx : Fractional.Nonterminal D c h δ x)
    (hy : Fractional.Nonterminal D c h (Fractional.ratio c h x) y)
    (hz : Fractional.Nonterminal D c h (Fractional.ratio c h y) z)
    (hw : Fractional.Nonterminal D c h (Fractional.ratio c h z) w) :
    2*progress c h z w≤progress c h x y := by
  have hxy := Fractional.next_denominator_strict D c h hp δ _ x y hx hy (Or.inl rfl)
  have hyz := Fractional.next_denominator_strict D c h hp _ _ y z hy hz (Or.inl rfl)
  have hfirst := progress_step_inequality D c h hp x y z hx.1.1 hy.1 hz.1.1
  have hsecond := progress_step_inequality D c h hp y z w hy.1.1 hz.1 hw.1.1
  exact two_step_halving_algebra _ _ _ _ _ _ _
    (Rat.le_of_lt (progress_positive D c h hp x y hx.1.1 hy))
    (Rat.le_of_lt (progress_positive D c h hp y z hy.1.1 hz))
    (hp x hx.1.1) (hp y hy.1.1) (hp z hz.1.1)
    (Rat.le_of_lt (hp w hw.1.1)) (Rat.le_of_lt hxy) (Rat.le_of_lt hyz)
    hfirst hsecond

end WYZ
end Paper2
