import CQC.CoverGeometry
import CQC.CoverLog
import CQC.HiddenSupport
import CQC.Curvature

/-! Slope ordering and curvature in the region selected by the integral
test. All coordinates are actual signed qubit means. -/
noncomputable section
namespace CQC.Cover.Plane
open Set MeasureTheory intervalIntegral CQC.MomentLift CQC.Hidden

def phi (x z : ℝ) := energy (x^2+z^2)/2 - g x - g z
def grad (x z : ℝ) := x*f (x^2+z^2) - A x
def delta (s : ℝ) := (1 - 1/f s) / s

structure Sector (x z : ℝ) : Prop where
  lo : 0 < x
  lt : x < z
  disk : x^2+z^2 < 1
  order : grad x z < grad z x

theorem sector_of_test {x z : ℝ} (hx : 0 < x) (hz : x < z)
    (hd : x^2+z^2 < 1) (hs : Geometry.positive x z) : Sector x z := by
  let r := Real.sqrt (x^2+z^2)
  have hzp := hx.trans hz
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have he : r^2 = x^2+z^2 := Real.sq_sqrt (by positivity)
  have ax : x < 1 := by nlinarith [sq_nonneg z]
  have az : z < 1 := by nlinarith [sq_nonneg x]
  have ar : r < 1 := by nlinarith
  have i := (Log.integrand_int hr.le ar).const_mul (z-x)
  have j := (Log.integrand_int hx.le ax).const_mul r
  have k := (Log.integrand_int hzp.le az).const_mul r
  have m := (integrable (sq_nonneg x) (sq_nonneg z) hd (x^2+z^2+x*z)).const_mul
    ((z-x)*r*(x*z))
  have cmp := intervalIntegral.integral_mono_on zero_le_one m ((i.add j).sub k)
    (by
      intro p hp
      dsimp [Log.integrand]
      have dx := Log.den_pos hx.le ax hp
      have dz := Log.den_pos hzp.le az hp
      have dr := Log.den_pos hr.le ar hp
      rw [he] at dr
      have u := kernel_identity x z (p^2) dr.ne' dx.ne' dz.ne'
      have a : z/(1-z^2*p^2) - x/(1-x^2*p^2) =
          (z-x) * ((1+x*z*p^2)/((1-x^2*p^2)*(1-z^2*p^2))) := by
        field_simp
        ring
      rw [mul_assoc, mul_assoc, ← u, he]
      have ab := congrArg (fun t : ℝ => r*t) a
      dsimp only at ab
      simp only [div_eq_mul_inv] at ab ⊢
      linarith only [ab])
  rw [integral_sub (i.add j) k, integral_add i j] at cmp
  simp only [intervalIntegral.integral_const_mul, Log.integral_atanh hx.le ax,
    Log.integral_atanh hzp.le az,Log.integral_atanh hr.le ar] at cmp
  have h := lt_of_lt_of_le (mul_pos
    (mul_pos (mul_pos (sub_pos.mpr hz) hr) (mul_pos hx hzp)) hs) cmp
  change 0 < (z-x)*A r + r*A x - r*A z at h
  refine ⟨hx,hz,hd,?_⟩
  rw [grad,grad,add_comm (z^2),show f (x^2+z^2) = A r/r from if_neg hr.ne']
  field_simp
  rw [div_lt_div_iff_of_pos_right hr]
  linarith only [h]

theorem f_strict {s t : ℝ} (hs : 0 ≤ s) (h : s < t) (ht : t < 1) :
    f s < f t := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f fp h
    (fun r hr => (cont_f (hs.trans hr.1) (hr.2.trans_lt ht)).continuousWithinAt)
    (fun r hr => deriv_f (hs.trans_lt hr.1) (hr.2.trans ht))
  have hp := fp_pos (hs.trans_lt hu.1) (hu.2.trans ht)
  rw [he,lt_div_iff₀ (sub_pos.mpr h),zero_mul] at hp
  exact sub_pos.mp hp

theorem grad_pos {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hd : x^2+z^2 < 1) :
    0 < grad x z := by
  have he : x*f (x^2) = A x := by
    rw [f,Real.sqrt_sq hx.le, H,if_neg hx.ne', mul_div_cancel₀ _ hx.ne']
  rw [grad,sub_pos,← he]
  exact mul_lt_mul_of_pos_left
    (f_strict (sq_nonneg x) (lt_add_of_pos_right _ (sq_pos_of_pos hz)) hd) hx

theorem delta_gt {x z : ℝ} (h : Sector x z) : 1/2 < delta (x^2+z^2) := by
  let r := Real.sqrt (x^2+z^2)
  have hx := h.lo
  have hz := h.lt
  have hd := h.disk
  have hp : 0 < x^2+z^2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have he : r^2 = x^2+z^2 := Real.sq_sqrt hp.le
  have ht : r < 1 := by nlinarith
  have ha := h.order
  rw [grad,grad,add_comm (z^2),show f (x^2+z^2) = A r/r from if_neg hr.ne'] at ha
  have hc := entropy_curvature (y := 0) hx hz hr ht
    (by rw [he]; ring) ((div_le_iff₀ (sub_pos.mpr hz)).mpr (by linarith only [ha]))
  have hk : r^2 < 2*k r := by
    rw [show r^2-z^2 = x^2 by linarith, show r^2-x^2 = z^2 by linarith] at hc
    have h1 : 0 < r^2*(x*z)^2 := by have := hx.trans hz; positivity
    exact sub_pos.mp (pos_of_mul_pos_left
      (show 0 < (2*k r-r^2)*(r^2*(x*z)^2) by linarith only [hc]) h1.le)
  rw [delta,lt_div_iff₀ hp,show f (x^2+z^2) = A r/r from if_neg hr.ne',
    one_div (A r/r),inv_div]
  change _ < k r
  linarith only [he,hk]

end CQC.Cover.Plane
