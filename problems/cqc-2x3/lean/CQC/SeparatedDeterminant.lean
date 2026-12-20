import CQC.SeparatedIntervals
import CQC.SeparatedOrder

/-! The endpoint certificates imply the two-order comparison for all
real parameters in the closed domain, including parallel directions. -/
noncomputable section
namespace CQC.Separated

def Ptest (w e f t a b : ℝ) :=
  price w e f t - shift w*(paired w e f*a^2 +
           other w e f*b^2 + 2*mix t e f*a*b)

private theorem discharge {w e f t a b z i : ℝ}
    (wl : 2/5 ≤ w) (wh : w ≤ 1)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (tl : 0 ≤ t) (th : t ≤ 1)
    (h : a^2+b^2-2*t*a*b ≤ 1-t^2)
    (hc : w^2*((a+b)^2/2-2*((a-b)^2/2)) ≤
      (1-3*t)*(1-w^2)+2*(1+w)*(e+f)/(1-cap))
    (zl : 0 ≤ z) (zh : z ≤ 1/8) (il : 0 ≤ i) (ih : i ≤ 2)
    (hi : i*((a+b)^2/2)+(2-i)*((a-b)^2/2) ≤ a^2-b^2)
    (hu : 0 ≤ bound w e f t z i 0)
    (hold : z ≠ 0 → i ≠ 0 → t ≤ 1/5 → 0 ≤ bound w e f t z i 1) :
    0 ≤ Ptest w e f t a b ∨ 0 ≤ Ptest w f e t b a := by
  have hx := coeff_well wl wh el eh fl fh tl th
  have hy := coeff_well wl wh fl fh el eh tl th
  have hq := (blend_y hx hy zl zh il ih).1
  obtain ⟨r,hr,hp,hq',hr'⟩ := geometry tl th h hc
  let d := blend (coeffs w e f t) (coeffs w f e t) z i
  unfold Ptest
  rw [← det_id, ← det_id]
  apply choose hx hy zl zh hi
  by_cases g : 0 ≤ d.p*(1+t)-d.q*(1-t)
  · have hpos := mul_nonneg (sub_nonneg.mpr hr') g
    simp only [bound,sub_zero,one_mul] at hu
    exact ray_bound hq th hp hq' hpos hu
  · have hs : ¬ (z=0 ∨ i=0 ∨ 1/5 ≤ t) :=
      fun h0 => g (slope hx hy zl zh il ih tl h0)
    push_neg at hs
    have lo := hold hs.1 hs.2.1 hs.2.2.le
    simp only [bound,sub_self,zero_mul] at lo
    have hv : 0 - w^2*(3-t)*r ≤ 0 :=
      sub_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg w) (by linarith)) hr)
    exact ray_bound hq th hp hq' (mul_nonneg_of_nonpos_of_nonpos hv (not_le.mp g).le) lo

/-- Both weighted two by two determinants cannot be negative. The
angle hypothesis is the uniform-plane inequality transported to
the biased plane. All bounds are independent of the measured laws. -/
theorem two_orders {w e f t a b : ℝ}
    (wl : 2/5 ≤ w) (wh : w ≤ 1)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (tl : 0 ≤ t) (th : t ≤ 1)
    (hab : b^2 ≤ a^2)
    (h : a^2+b^2-2*t*a*b ≤ 1-t^2)
    (hc : w^2*((a+b)^2/2-2*((a-b)^2/2)) ≤
      (1-3*t)*(1-w^2)+2*(1+w)*(e+f)/(1-cap)) :
    0 ≤ Ptest w e f t a b ∨ 0 ≤ Ptest w f e t b a := by
  obtain ⟨i,hi,hs⟩ := selector hab
  have il : 0 ≤ i := by rcases hi with rfl|rfl <;> norm_num
  have ih : i ≤ 2 := by rcases hi with rfl|rfl <;> norm_num
  rcases le_total w (21/50) with l|r
  · apply discharge wl wh el eh fl fh tl th h hc
      (by norm_num : (0:ℝ) ≤ 1/8) le_rfl il ih hs
    · rcases hi with rfl|rfl
      · exact smallZero wl l el eh fl fh tl th
      · exact smallTwo wl l el eh fl fh tl th
    · intro _ hn ht
      rw [hi.resolve_left hn]
      exact smallEnd wl l el eh fl fh tl ht
  · apply discharge wl wh el eh fl fh tl th h hc
      (show (0:ℝ) ≤ 0 by norm_num) (by norm_num) il ih hs
    · have up := largeZero r wh el eh fl fh tl th
      simpa only [bound,blend,zero_mul] using up
    · intro hn
      exact (hn rfl).elim

end CQC.Separated
