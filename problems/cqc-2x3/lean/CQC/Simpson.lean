import CQC.Radial

/-! Scalar part of the product comparison. Start from the covariance bounds,
including the separately certified qutrit Gram inequality. Both the Bernstein
step and the remainder used when x = z = 0 are explicit. -/
noncomputable section
namespace CQC.Simpson

def B0 (V W c d : ℝ) := 4*V*W-c^2-d^2
def B1 (V W I J c m d : ℝ) := 2*V*W+V*J+W*I-m*c-c^2-d^2
def B2 (V W I J c m d : ℝ) :=
  (4*V*W+2*V*I+6*V*J+6*W*I+2*W*J+4*I*J-4*(c+m)^2-5*d^2)/6
def B3 (V W I J d : ℝ) := ((I+J)*(V+W+I+J)-d^2)/2

def poly (V W I J c m d t : ℝ) :=
  2*t^2*(I+J)*(V+W+t*(I+J)) + 4*(1-t)*(V+t*I)*(W+t*J)
  - (1-t)*((1+t)*c+2*t*m)^2 - (1+t)*d^2

theorem bernstein (V W I J c m d t : ℝ) :
    poly V W I J c m d t =
    B0 V W c d * (1-t)^3 + 4*B1 V W I J c m d*t*(1-t)^2 +
    6*B2 V W I J c m d*t^2*(1-t) + 4*B3 V W I J d*t^3 := by
  unfold poly B0 B1 B2 B3
  ring

private theorem poly_sign {a b c d t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : 0 ≤ 2*b+3*c) (hf : 0 ≤ 3*c+2*d)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ a*(1-t)^3 + 4*b*t*(1-t)^2 + 6*c*t^2*(1-t) + 4*d*t^3 := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h1 : 0 ≤ a*(1-t)^4 + (a+4*b)*t*(1-t)^3 +
      2*(2*b+3*c)*t^2*(1-t)^2 + 2*(3*c+2*d)*t^3*(1-t) + 4*d*t^4 := by
    positivity
  convert h1 using 1
  ring

/-- Hypotheses ht, hi, hj are variance bounds. h3 is the independent
qutrit comparison. The right side of the product square retains a
nonnegative t^4 remainder. -/
theorem covariance_square {V W I J c m d t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hV : I ≤ V) (hW : J ≤ W)
    (hc : c^2+d^2 ≤ V*W) (hm : m^2 ≤ (V-I)*(W-J))
    (hd : d^2 ≤ W*I+V*J)
    (h3 : (c+m)^2+9/4*d^2 ≤ (V+2*I)*(W+2*J)) :
    (1-t)^2 * ((V-W+t*(I-J))^2+((1+t)*c+2*t*m)^2) +
      (1-t^2)*d^2 + t^4*(I+J)^2 ≤ ((1-t)*(V+W)+t*(I+J))^2 := by
  have hv := hi.trans hV
  have hw := hj.trans hW
  have hi' := sub_nonneg.mpr hV
  have hj' := sub_nonneg.mpr hW
  have hcm : 2*m*c ≤ V*(W-J)+W*(V-I) := by
    have hsq : (m*c)^2 ≤ ((V-I)*(W-J))*(V*W) := by
      rw [mul_pow]
      exact mul_le_mul hm (by nlinarith [sq_nonneg d]) (sq_nonneg c) (by positivity)
    have ha : 0 ≤ V*(W-J)+W*(V-I) := by positivity
    nlinarith only [hsq, ha, sq_nonneg (V*(W-J)-W*(V-I))]
  have p0 : 0 ≤ B0 V W c d := by
    unfold B0
    linarith [mul_nonneg hv hw]
  have p1 : 0 ≤ B1 V W I J c m d := by
    unfold B1
    linarith [mul_nonneg hv hj, mul_nonneg hw hi]
  have p3 : 0 ≤ B3 V W I J d := by
    unfold B3
    nlinarith [mul_nonneg hv hi, mul_nonneg hw hj, sq_nonneg (I+J)]
  have p12 : 0 ≤ 2*B1 V W I J c m d + 3*B2 V W I J c m d := by
    unfold B1 B2
    linarith only [hc,hcm,h3,sq_nonneg d,sq_nonneg (I-J),
      mul_nonneg hi' hi,mul_nonneg hj' hj,mul_nonneg hi' hj,mul_nonneg hj' hi]
  have p23 : 0 ≤ 3*B2 V W I J c m d + 2*B3 V W I J d := by
    unfold B2 B3
    linarith only [h3,sq_nonneg d,sq_nonneg (I-J),
      mul_nonneg hi' hi,mul_nonneg hj' hj,sq_nonneg I,sq_nonneg J]
  have pp : 0 ≤ poly V W I J c m d t := by
    rw [bernstein]
    exact poly_sign p0 p1 p3 p12 p23 ht ht'
  unfold poly at pp
  linarith only [mul_nonneg (sub_nonneg.mpr ht') pp]

/-- Final real-variable step in the Simpson comparison. -/
theorem simpson_gap {A U a b d L x y z : ℝ}
    (hL : L = x^2+y^2+z^2) (hA : 0 ≤ A) (hu : L*U ≤ A)
    (hs : L^2*(a^2+b^2)+L*d^2 ≤ A^2) :
    0 ≤ 2*A-U*(x^2+z^2)-a*(z^2-x^2)+2*b*x*z+2*y*d := by
  have h0 : 0 ≤ L := by rw [hL]; positivity
  rcases h0.eq_or_lt with h | h
  · have hx : x = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx,hy,hz,hA]
  let r := a*(z^2-x^2)-2*b*x*z-2*y*d
  have cs :
      (L^2*(a^2+b^2)+L*d^2)*(L+y^2)^2 - (L*r)^2 =
      L^2*(2*x*z*a+(z^2-x^2)*b)^2 +
      L*(2*L*y*a+(z^2-x^2)*d)^2 +
      L*(2*L*y*b-2*x*z*d)^2 := by
    dsimp [r]
    rw [hL]
    ring
  have h1 : (L*r)^2 ≤ (A*(L+y^2))^2 := by
    rw [mul_pow A]
    have h2 : 0 ≤ (L^2*(a^2+b^2)+L*d^2)*(L+y^2)^2 - (L*r)^2 := by
      rw [cs]
      positivity
    exact (sub_nonneg.mp h2).trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have h2 : L*r ≤ A*(L+y^2) := by
    nlinarith only [h1,show 0 ≤ A*(L+y^2) by positivity]
  apply nonneg_of_mul_nonneg_right _ h
  dsimp [r] at h2
  linarith only [h2, mul_le_mul_of_nonneg_right hu
    (show 0 ≤ x^2+z^2 by positivity), congrArg (fun v => v*A) hL]

end CQC.Simpson
