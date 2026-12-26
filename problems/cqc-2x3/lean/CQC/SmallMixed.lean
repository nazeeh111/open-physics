import CQC.SmallKernel

/-! The mixed term is needed only when the increments have opposite
signs. The coordinate changed first is chosen to stay in the disk. -/
noncomputable section
namespace CQC.Small.Kernel
open Set

def mixed (s x z : ℝ) := 8*s^2*x*z/(1-s*(x^2+z^2))^3

theorem inv_square_support {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2*(a-b)/a^3 ≤ (1/b)^2-(1/a)^2 := by
  have h : (1/b)^2-(1/a)^2-2*(a-b)/a^3 =
      (a-b)^2*(a+2*b)/(a^3*b^2) := by field_simp; ring
  apply sub_nonneg.mp
  rw [h]
  positivity

variable {s x z u v : ℝ}

theorem slope_support (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x)
    (hd : x^2+z^2 < 1) (he : x^2+v^2 < 1) :
    mixed s x z*(v-z) ≤ slope s (v^2) x - slope s (z^2) x := by
  have ha := den hs (sq_nonneg _) hd
  have hb := den hs (sq_nonneg _) he
  have hn := hs.1
  have h : 4*s*z*(v-z)/(1-s*(x^2+z^2))^3 ≤
      (1/(1-s*(x^2+v^2)))^2-(1/(1-s*(x^2+z^2)))^2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (pow_nonneg ha.le 3))
      (inv_square_support ha hb)
    linarith only [mul_nonneg hn (sq_nonneg (v-z))]
  unfold mixed slope value
  rw [add_comm (v^2) (x^2),add_comm (z^2) (x^2)]
  rw [← mul_sub]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*s*x by positivity))
  ring

theorem slope_order (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hv : z ≤ v) (he : x^2+v^2 < 1) : slope s (z^2) x ≤ slope s (v^2) x := by
  rw [add_comm] at he
  have ha := pow_le_pow_left₀ hz hv 2
  have hm := mono hs (sq_nonneg _) ha he
  have hp := positive hs (sq_nonneg z) ((add_le_add ha le_rfl).trans_lt he)
  have hn := hs.1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hm 2)
    (show 0 ≤ 2*s*x by positivity)

theorem mixed_nonnegative (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hd : x^2+z^2 < 1) : 0 ≤ mixed s x z := by
  have ha := den hs (sq_nonneg _) hd
  exact div_nonneg (by positivity) (pow_nonneg ha.le _)

theorem slope_cross (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hd : x^2+z^2 < 1) (he : x^2+v^2 < 1) (hp : x ≤ u ∨ v ≤ z) :
    mixed s x z*min 0 ((u-x)*(v-z)) ≤
      (slope s (v^2) x-slope s (z^2) x)*(u-x) := by
  have h0 := mul_nonpos_of_nonneg_of_nonpos (mixed_nonnegative hs hx hz hd)
    (min_le_left 0 ((u-x)*(v-z)))
  rcases hp with h|h
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mixed_nonnegative hs hx hz hd)) ?_
    rw [mul_comm (u-x),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (slope_support hs hx hd he) (sub_nonneg.mpr h)
  rcases le_total x u with a|a
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mixed_nonnegative hs hx hz hd)) ?_
    rw [mul_comm (u-x),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (slope_support hs hx hd he) (sub_nonneg.mpr a)
  exact h0.trans (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
    (slope_order hs hx hv h hd)) (sub_nonpos.mpr a))

end CQC.Small.Kernel
