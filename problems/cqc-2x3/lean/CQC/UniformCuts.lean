import CQC.Radial
import Mathlib.Tactic.LinearCombination

/-!
Arithmetic in Sections 3 to 5 of "Complementary correlations near
one uniform qutrit readout". The tests are conditional on the
moment and finite-table estimates of the paper.
-/

noncomputable section
namespace CQC.UniformCuts

/-- The geometric mean remainder in Lemma 3.1. -/
theorem remainder {a b l : ℝ} (hb : 0 ≤ b) (hl : b ≤ l)
    (hs : 3*l ≤ a+2*b) : 6*(l-b)^2 ≤ a*(a-l) := by
  have h₁ : 3*(l-b) ≤ a := by linarith
  have h₂ : 2*(l-b) ≤ a-l := by linarith
  linarith only [mul_le_mul h₁ h₂ (by linarith : 0 ≤ 2*(l-b)) (by linarith : 0 ≤ a)]

/-- Completing the square with weights 1 and 1/6. -/
theorem sum_error {s t d f : ℝ} (h₁ : s^2 ≤ d-f) (h₂ : 6*t^2 ≤ f) :
    6*(s+t)^2 ≤ 7*d := by
  linarith only [h₁,h₂,sq_nonneg (s-6*t)]

/-- A version of the bound for the imaginary coordinate. -/
theorem hidden {a b c : ℝ} (hc : c^2 ≤ 28) :
    (a+c*b)^2+b^2 ≤ 30*(a^2+b^2) := by
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg a),
    mul_le_mul_of_nonneg_right hc (sq_nonneg b), sq_nonneg (c*a-b), sq_nonneg a]

theorem limit_product {m w : ℝ} (hw : 0 < w)
    (h : m^2 ≤ (49/4)*m*w+(19/8)*w^2) : m ≤ 13*w := by
  by_contra! he
  have h₁ := mul_pos (sub_pos.mpr he) (show 0 < m+3/4*w by linarith)
  linarith only [h,h₁,sq_nonneg w]

theorem moment {a b m w i j : ℝ} (hm : 0 ≤ m) (hb : m ≤ 13*w)
    (hj : a*b ≤ 9*(m^2+i+j)) (hk : i+j ≤ 3*w^2) :
    a*b ≤ 1600*w^2 := by
  have t := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 13*w + m by linarith)
  linarith only [t,hj,hk,sq_nonneg w]

theorem cap {p x d z : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ z)
    (ha : p*x ≤ 1) (hs : 1 ≤ d) (hd : (1-x)*d ≤ z)
    (hc : 3*p^2 ≤ 1600*d) : p ≤ 25*z := by
  by_cases h : 1/25 ≤ x
  · linarith only [ha,hk,mul_le_mul_of_nonneg_left h hp]
  · have hu : 24/25*d ≤ z := by
      linarith only [hd,mul_le_mul_of_nonneg_right (le_of_not_ge h) (by linarith : 0 ≤ d)]
    by_contra! hf
    have h' := mul_pos (show 0 < p-24*d by linarith) (show 0 < p+24*d by linarith)
    linarith only [hc,h',hs,mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ d by linarith)]

/-- The scalar comparison at the common supporting plane. Here m is
the square root of the smallest occupied Q probability. -/
theorem compare {e r f m g s t : ℝ}
    (he : 0 < e) (hr : 0 < r) (hm : 0 < m) (hm' : m^2 ≤ 1/2)
    (hf : f ≤ 113/100) (hg : g ≤ 25) (hs : s^2 ≤ e*r) (ht : t^2 ≤ f*r)
    (hu : r ≤ e + g*e*r/m + 2*s)
    (hl : 1 ≤ f*r + g*r/m + 4*t) : m < 360*e := by
  by_contra! h
  have gr : g*e*r/m ≤ (25/360)*r := by
    apply (div_le_iff₀ hm).mpr
    have h₁ := mul_le_mul_of_nonneg_right hg he.le
    have h₂ : g*e ≤ (25/360)*m := by linarith only [h₁,h]
    linarith only [mul_le_mul_of_nonneg_right h₂ hr.le]
  have h₀ : r < 27/4*e := by
    by_contra! h₁
    have h₂ : s ≤ 77/200*r := by
      by_contra! h₃
      have hp := mul_pos (sub_pos.mpr h₃) (show 0 < s+77/200*r by linarith)
      linarith only [hp,hs,mul_le_mul_of_nonneg_right h₁ hr.le,sq_nonneg r]
    linarith only [hu,h₂,gr,h₁,hr]
  have h₁ : r ≤ 3/160*m := by linarith only [h₀,h]
  have hm₁ : m ≤ 71/100 := by
    by_contra! h'
    linarith only [hm',sq_nonneg (m-71/100),h']
  have fr : f*r ≤ 151/10000 := by
    linarith only [mul_le_mul_of_nonneg_right hf hr.le,h₁,hm₁]
  have hh : g*r/m ≤ 75/160 := by
    apply (div_le_iff₀ hm).mpr
    linarith only [mul_le_mul_of_nonneg_right hg hr.le,h₁]
  have tt : t ≤ 123/1000 := by
    by_contra! h'
    linarith only [fr,ht,sq_nonneg (t-123/1000),h']
  linarith only [hl,tt,fr,hh]

/-- The exact threshold used on the first two coordinates. -/
theorem positive_mass {s m : ℝ} (hs : s ≤ 1/500000) (hm : 0 < m)
    (hq : 1-2*s ≤ 3*m^2) : 360/630 < m := by
  by_contra! h
  linarith only [hq,hs,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 360/630+m by linarith)]

theorem cost {s L d : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/500000)
    (h : (L-1)*3*(1-(400*s)^2) ≤ (400*s)^2)
    (hd : 0 ≤ d) (hb : d ≤ 8) : d*(L-1)/800 ≤ 534*s^2 := by
  have t₀ : (400*s)^2 ≤ 1/1000000 := by
    linarith only [mul_nonneg (show 0 ≤ 1/1000-400*s by linarith)
      (show 0 ≤ 1/1000+400*s by positivity)]
  by_cases t : L ≤ 1
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr t),sq_nonneg s]
  have u := mul_le_mul_of_nonneg_left t₀ (show 0 ≤ L-1 by linarith)
  have v := mul_le_mul_of_nonneg_right hb (show 0 ≤ L-1 by linarith)
  linarith only [h,u,v,sq_nonneg s]

theorem small_side {s e y : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/500000)
    (he : 1/630 < e) (hy : 0 ≤ y) (hy' : y^2 = 1-2*s) :
    (107/500:ℝ) + 534*(s/e)^2 < 5/(23*(201/200))*(y-2*(s/e))^2 := by
  have ep : 0 < e := by linarith
  have ht : s/e ≤ 126/100000 := (div_le_iff₀ ep).mpr (by linarith)
  have ht₂ : (s/e)^2 ≤ (126/100000:ℝ)^2 := by
    have u := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 126/100000+s/e by positivity)
    linarith only [u]
  have yu : 99999/100000 ≤ y := by
    by_contra! h
    linarith only [hy',hs',mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ 99999/100000+y by positivity)]
  linarith only [ht₂,ht,yu,sq_nonneg ((y-2*(s/e))-99747/100000)]

theorem large_side {s d t b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/500000)
    (hb : 0 < b) (ht : 0 ≤ t)
    (hu : 5/(23*(1+4*s))*t ≤ d+9/2*s*b)
    (hk : d ≤ 107/500*t) (hl : (9/100:ℝ)^2*b ≤ (1+2*s)*d) : False := by
  have h : (217/1000:ℝ) ≤ 5/(23*(1+4*s)) := by
    apply (le_div_iff₀ (show 0 < 23*(1+4*s) by positivity)).mpr
    linarith
  have a := mul_le_mul_of_nonneg_right h ht
  have u := mul_le_mul_of_nonneg_right hs' hb.le
  have v := mul_le_mul_of_nonneg_left hk hs
  have q := mul_le_mul_of_nonneg_right hs' ht
  linarith only [hl,hk,v,q,hu,u,a,hb]

end CQC.UniformCuts
