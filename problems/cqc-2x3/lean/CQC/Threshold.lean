import CQC.Radial

/-! Algebra for the qutrit measurement-pair bound on a single threshold.
The two scalar projection coordinates are nonnegative lengths. In the last
lemma image masses are normalized by the positive part of the pencil. -/

noncomputable section
namespace CQC.Threshold

/-- The diameter for opposite signs controls that for equal signs. -/
theorem diameters {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a^2+2*a*b/3+b^2 ≤ 1) :
    (a+b+Real.sqrt (a^2+b^2-2*a*b/3))/2 ≤ 1 ∧
    Real.sqrt (a^2+b^2+2*a*b/3) ≤ 1 := by
  have ht := mul_nonneg ha hb
  have he : 0 ≤ a^2+b^2-2*a*b/3 := by nlinarith [sq_nonneg (a-b)]
  have ho : 0 ≤ a^2+b^2+2*a*b/3 := by positivity
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have h : 0 ≤ 1-a-b+2*a*b/3 := by nlinarith [sq_nonneg (1-a-b)]
  constructor
  · have he' : Real.sqrt (a^2+b^2-2*a*b/3) ≤ 2-a-b := by
      nlinarith only [Real.sq_sqrt he, h,
        show 0 ≤ 2-a-b by linarith]
    linarith
  · nlinarith only [Real.sq_sqrt ho,hab]

/-- For two unit rays with squared overlap 1/3 decompose a unit test vector
along the second ray and its perpendicular. The upper bound on the first
amplitude uses Cauchy–Schwarz with lengths c and d. -/
private theorem ray_upper {a b c d x y z R : ℝ}
    (ha : 0 ≤ a) (hc : c^2 = 1/3) (hd : d^2 = 2/3)
    (hxy : x^2+y^2=1) (hz : 0 ≤ z) (hproj : z ≤ c*x+d*y)
    (h1 : 0 ≤ R - (a/3+b)) (h2 : 0 ≤ R - 2*a/3)
    (hdet : 0 ≤ R^2 - (a+b)*R + 2*a*b/3) :
    a*z^2+b*x^2 ≤ R := by
  have hzz : z^2 ≤ (c*x+d*y)^2 := by nlinarith
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hzz ha) (b*x^2))
  have hab : (a*c*d)^2 ≤ (R-(a/3+b))*(R-2*a/3) := by
    rw [mul_pow, mul_pow, hc, hd]
    linarith only [hdet]
  have hxy' : (2*a*c*d*x*y)^2 ≤ ((R-(a/3+b))*x^2 + (R-2*a/3)*y^2)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hab (sq_nonneg (x*y)),
      sq_nonneg ((R-(a/3+b))*x^2 - (R-2*a/3)*y^2)]
  have h3 : 2*a*c*d*x*y ≤ (R-(a/3+b))*x^2 + (R-2*a/3)*y^2 := by
    nlinarith only [hxy',show 0 ≤ (R-(a/3+b))*x^2 + (R-2*a/3)*y^2 by positivity]
  linarith only [h3,congrArg (fun t => R*t) hxy,congrArg (fun t => a*x^2*t) hc,
    congrArg (fun t => a*y^2*t) hd]

theorem mub_rays {a b c d x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a^2+2*a*b/3+b^2 ≤ 1)
    (hc : c^2 = 1/3) (hd : d^2 = 2/3)
    (hxy : x^2+y^2=1) (hz : 0 ≤ z) (hproj : z ≤ c*x+d*y) :
    a*z^2+b*x^2 ≤ 1 ∧ a*z^2-b*x^2 ≤ (1+a-b)/2 := by
  have ht := mul_nonneg ha hb
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have h : 0 ≤ 1-a-b+2*a*b/3 := by nlinarith [sq_nonneg (1-a-b)]
  constructor
  · exact ray_upper ha hc hd hxy hz hproj
      (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb1)]) (by linarith)
      (by linarith only [h])
  · rw [sub_eq_add_neg, ← neg_mul]
    exact ray_upper ha hc hd hxy hz hproj (by linarith)
      (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb1)]) (by linarith only [hab])

/-- The symmetric threshold weights are feasible and compatible with the
three-quarter qubit inequality. -/
theorem symmetric {p q c : ℝ} (hc : 0 ≤ c)
    (hs : Real.sqrt (3/8)*(p+q) ≤ c) :
    p+q ≤ 7/4*c := by
  have h : (4/7 : ℝ) ≤ Real.sqrt (3/8) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/8),
      Real.sqrt_nonneg (3/8)]
  rcases le_total (p+q) 0 with h0 | h0
  · linarith
  · linarith only [hs, mul_le_mul_of_nonneg_right h h0]

/-- The exact pointwise comparison used after integrating on a line. -/
theorem line_integrand {p q c x y z : ℝ} (hp : p ≤ c) (hq : q ≤ c) (hc : 0 ≤ c)
    (hs : p+q ≤ 7/4*c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x+3/4*y ≤ z) (hy' : y+3/4*x ≤ z) :
    x*p+y*q ≤ z*c := by
  rcases le_total x y with h | h
  · linarith only [mul_le_mul_of_nonneg_left hs hx,
      mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h),mul_le_mul_of_nonneg_right hy' hc]
  · linarith only [mul_le_mul_of_nonneg_left hs hy,
      mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h),mul_le_mul_of_nonneg_right hx' hc]

end CQC.Threshold
