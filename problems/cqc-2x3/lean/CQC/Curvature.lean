import CQC.Slope

/-! The entropy Hessian criterion in the positive, strictly ordered sector.
The final result proves positivity of the determinant of the two-dimensional
Schur complement after multiplication by r⁴. -/
noncomputable section
namespace CQC

theorem A_sub {x z : ℝ} (hz : 0 < z) (hx : z < x) (hx1 : x < 1) :
    A ((x-z)/(1-x*z)) = A x - A z := by
  have h1 : 0 < 1 - x*z := by nlinarith
  have h2 : 0 < 1 - z := by linarith
  have h3 : 0 < 1 - x := by linarith
  have h4 : 0 < 1 + z := by linarith
  have h5 : 0 < 1 + x := by linarith
  have hp : 1 + (x-z)/(1-x*z) = (1+x)*(1-z)/(1-x*z) := by
    field_simp
    ring
  have hm : 1 - (x-z)/(1-x*z) = (1-x)*(1+z)/(1-x*z) := by
    field_simp
    ring
  unfold A
  rw [hp, hm, Real.log_div (mul_pos h5 h2).ne' h1.ne',
    Real.log_div (mul_pos h3 h4).ne' h1.ne', Real.log_mul h5.ne' h2.ne',
    Real.log_mul h3.ne' h4.ne']
  ring

theorem scaled_secant {x z r : ℝ} (hz : 0 < z) (hx : z < x) (hx1 : x < 1)
    (hr : 0 < r) (hr1 : r < 1) (h : (A x - A z)/(x-z) ≤ A r/r) :
    k ((x-z)/(1-x*z)) * (1-x*z) ≤ k r-x*z := by
  have h1 : 0 < 1-x*z := by nlinarith
  have ht0 : 0 < (x-z)/(1-x*z) := div_pos (sub_pos.mpr hx) h1
  have ht1 : (x-z)/(1-x*z) < 1 := by
    rw [div_lt_iff₀ h1]
    nlinarith
  have htA := ht0.trans (A_gt ht0 ht1)
  rw [A_sub hz hx hx1] at htA
  have hrA := hr.trans (A_gt hr hr1)
  rw [div_le_div_iff₀ (sub_pos.mpr hx) hr] at h
  rw [k, k, A_sub hz hx hx1]
  field_simp
  rw [div_le_div_iff₀ (mul_pos h1 htA) hrA]
  linarith only [mul_le_mul_of_nonneg_left h h1.le]

private theorem slope_buffer {t l : ℝ} (ht : 0 < t) (hl : 2 ≤ l) (hl' : 3 ≤ l+3*t) :
    2+3*t*(1-t) ≤ (1+t)*l := by
  rcases le_total t (1/3) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hl' (show 0 ≤ 1+t by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+t by linarith)]

private theorem radial_ineq {r t u : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : 0 < t) (ht1 : t < 1) (hu : 0 < u) (hu1 : u < 1)
    (hrk : 2*k r ≤ r^2) (hsect : k t * (1-u) ≤ k r-u) :
    (t*(1-u))^2 < r^2 - 2*u - (r^2-2*k r)*u^2/(k r)^2 := by
  have hk := k_pos hr hr1
  have hk1 : k r ≤ 1/2 := by nlinarith
  have hL : 2 ≤ L r := by rw [L, le_div_iff₀ hk]; exact hrk
  have hbuf := slope_buffer hk hL (slope_from_zero hr hr1 hk1)
  have hkt := k_pos ht ht1
  have hkt1 : k t < 1 := by nlinarith [k_lt_sq ht ht1]
  have htr : t < r := by
    by_contra! he
    nlinarith [k_mono hr he ht1]
  have hs := radial_slope ht htr hr1 hk1
  have hbase : 0 < 1-u := by linarith
  have hd : 0 < k r-u := by nlinarith
  have h1 : t^2 < k t*(L r+3*(k r-k t)) := by
    have h2 : L t * k t = t^2 := div_mul_cancel₀ _ hkt.ne'
    linarith only [h2, mul_lt_mul_of_pos_right hs hkt]
  have hb : 0 < (1-u)*(L r+3*k r) - 3*((k r-u)+k t*(1-u)) := by
    nlinarith [mul_le_mul_of_nonneg_left hL hbase.le,
      mul_le_mul_of_nonneg_right hk1 hbase.le]
  have h2 : (t*(1-u))^2 < (k r-u)*((1-u)*L r+3*u*(1-k r)) := by
    linarith only [mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hbase),
      mul_nonneg (sub_nonneg.mpr hsect) hb.le]
  have h3 : (1-u)*L r+3*u*(1-k r) ≤ L r + (L r-2)*u/k r := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_right hbuf hu.le]
  refine (h2.trans_le (mul_le_mul_of_nonneg_left h3 hd.le)).trans_eq ?_
  unfold L
  field_simp
  ring

/-- Positive determinant in the supporting region, with all entropy
logarithms made explicit via A. -/
theorem entropy_curvature {x y z r : ℝ} (hz : 0 < z) (hx : z < x)
    (hr : 0 < r) (hr1 : r < 1) (hsq : r^2 = x^2+y^2+z^2)
    (h : (A x - A z)/(x-z) ≤ A r/r) :
    0 < k r^2 * (r^2-x^2)*(r^2-z^2) - (r^2-k r)^2 * x^2*z^2 := by
  have hx0 := hz.trans hx
  have hx1 : x < 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have hu := mul_pos hx0 hz
  have hu1 : x*z < 1 := by nlinarith
  have hk := k_pos hr hr1
  have core : (r^2-2*k r)*(x*z)^2 < y^2*k r^2 := by
    rcases lt_or_ge (r^2) (2*k r) with hsmall | hlarge
    · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (sub_neg.mpr hsmall) (sq_pos_of_pos hu))
        (by positivity)
    · have hp := sub_pos.mpr hu1
      have ht := div_pos (sub_pos.mpr hx) hp
      have ht1 : (x-z)/(1-x*z) < 1 := by rw [div_lt_iff₀ hp]; nlinarith
      have ha := radial_ineq hr hr1 ht ht1 hu hu1 hlarge (scaled_secant hz hx hx1 hr hr1 h)
      rw [div_mul_cancel₀ _ hp.ne'] at ha
      rw [← div_lt_iff₀ (sq_pos_of_pos hk)]
      linarith only [ha, hsq]
  have hd : k r^2 * (r^2-x^2)*(r^2-z^2) - (r^2-k r)^2 * x^2*z^2 =
      r^2*(y^2*k r^2 - (r^2-2*k r)*(x*z)^2) := by
    rw [hsq]
    ring
  rw [hd]
  exact mul_pos (sq_pos_of_pos hr) (sub_pos.mpr core)

end CQC
