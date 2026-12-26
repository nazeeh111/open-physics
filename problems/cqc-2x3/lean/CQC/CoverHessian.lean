import CQC.CoverSecant

/-! Directional curvature from completing two scalar squares, without a
matrix inverse. The two coefficients retain the crossed order of the means. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

def form (x z a b : ℝ) :=
  (H (x^2+z^2) - axisCost x)*a^2 + (H (x^2+z^2) - axisCost z)*b^2 +
    2*rate (x^2+z^2)*(x*a+z*b)^2

theorem young (x y : ℝ) {h : ℝ} (hh : 0 < h) :
    2*x*y ≤ h*x^2 + 1/h*y^2 := by
  have a := div_nonneg (sq_nonneg (h*x-y)) hh.le
  have k : (h*x-y)^2 / h = h*x^2 + 1/h*y^2 - 2*x*y := by field_simp;ring
  exact sub_nonneg.mp (k ▸ a : 0 ≤ h*x^2 + 1/h*y^2 - 2*x*y)

theorem radial_dual {x z : ℝ} (hs : 0 < x^2+z^2) (hd : x^2+z^2 < 1)
    (a b u v : ℝ) :
    2*(a*u+b*v) ≤ H (x^2+z^2)*(a^2+b^2)+2*rate (x^2+z^2)*(x*a+z*b)^2 +
      (1/H (x^2+z^2)*(u^2+v^2) - (1-depth (x^2+z^2))*(x*u+z*v)^2) := by
  let s := x^2+z^2
  have hh := H_pos hs hd
  have d : 1/H s = 1-s*depth s := by
    have c : 0 < s := hs
    rw [depth,mul_div_cancel₀ _ c.ne']
    ring
  have r : 1/(1-s) = H s + 2*s*rate s := by
    have c : 0 < s := hs
    rw [rate, mul_div_cancel₀ _ (by positivity : 2*s≠0)]
    ring
  have l1 := young (z*a-x*b) (z*u-x*v) hh
  have l2 := young (x*u+z*v) (x*a+z*b) (sub_pos.mpr hd)
  have e := add_le_add l1 l2
  apply le_of_mul_le_mul_left _ hs
  change 2*_ * _ + 2*_ * _ ≤ H s*_+1/H s*_+((1-s)*_+1/(1-s)*_) at e
  change s*_ ≤ s*(H s*_+2*rate s*_+(1/H s*_- (1-depth s)*_))
  rw [r,d] at e
  rw [d]
  unfold s at e ⊢
  linarith only [e]

theorem cross_split (x z u v d : ℝ) :
    (1-x^2)*u^2+(1-z^2)*v^2 -
      ((1-(x^2+z^2)*d)*(u^2+v^2) - (1-d)*(x*u+z*v)^2) =
    (1-d)*(z*u+x*v)^2+(2*d-1)*(z^2*u^2+x^2*v^2) := by ring

theorem strong_form {x z : ℝ} (hs : 0 < x^2+z^2) (hd : x^2+z^2 < 1)
    (h : 1/2 ≤ depth (x^2+z^2)) (a b : ℝ) :
    (2*depth (x^2+z^2)-1)*(z^2*a^2+x^2*b^2) ≤ form x z a b := by
  let d := depth (x^2+z^2)
  let u := axisCost x * a
  let v := axisCost z * b
  have hx : 0 < 1-x^2 := by linarith only [hd,sq_nonneg z]
  have hz : 0 < 1-z^2 := by linarith only [hd,sq_nonneg x]
  have ca : 1 ≤ axisCost x := (one_le_div hx).mpr (by linarith [sq_nonneg x])
  have cb : 1 ≤ axisCost z := (one_le_div hz).mpr (by linarith [sq_nonneg z])
  have h1 : (1-x^2)*u^2 = axisCost x*a^2 := by unfold u axisCost;field_simp;ring
  have h2 : (1-z^2)*v^2 = axisCost z*b^2 := by unfold v axisCost;field_simp;ring
  have ha : a^2 ≤ u^2 := by
    rw [show u = axisCost x*a from rfl,mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ca)
  have hb : b^2 ≤ v^2 := by
    rw [show v = axisCost z*b from rfl,mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ cb)
  have h3 := radial_dual hs hd a b u v
  have h4 := cross_split x z u v d
  rw [h1,h2] at h4
  have ha' : 1/H (x^2+z^2) = 1-(x^2+z^2)*d := by
    unfold d depth
    rw [mul_div_cancel₀ _ hs.ne']
    ring
  rw [ha'] at h3
  have h5 : 0 ≤ (1-d)*(z*u+x*v)^2 :=
    mul_nonneg (sub_nonneg.mpr (depth_range hs hd).2.le) (sq_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ha (sq_nonneg z)) (mul_le_mul_of_nonneg_left hb (sq_nonneg x)))
    (by change 0 ≤ 2*depth (x^2+z^2)-1; linarith only [h] : 0 ≤ 2*d-1)
  have ax : a*u = axisCost x*a^2 := by unfold u; ring
  have bz : b*v = axisCost z*b^2 := by unfold v; ring
  rw [ax,bz] at h3
  unfold form
  change (2*d-1)*_ ≤ _
  change 2*_ ≤ _ + (_ - (1-d)*_) at h3
  linarith only [h3,h4,h5,h6]

end CQC.Cover.Support
