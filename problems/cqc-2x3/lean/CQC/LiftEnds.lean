import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational endpoint tests in the orientation bound. Each expansion below
has nonnegative coefficients in r and 1-r after the stated constant is removed.
The polynomial identities are verified in the kernel. -/
noncomputable section
namespace CQC.Lift

def first (r : ℝ) : ℝ :=
  2*((1+r^2/3+r^4/5+r^6/7+r^8/9)-307/1000)*(1-r*(1/3+307/1000))-1

def last (r : ℝ) : ℝ :=
  (1+r)*(1-307/1000*(2+r))-(1-r^2)*(r/3+r^3/5)-r^5/7

set_option maxHeartbeats 2000000 in
theorem first_positive {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) :
    3/1000 < first r := by
  have ht : 0 ≤ 1-r := sub_nonneg.mpr hs
  have he : first r - 3/1000 =
      383/1000*(1-r)^11 +
      1662749/500000*r*(1-r)^10 +
      1928497/150000*r^2*(1-r)^9 +
      25947469/900000*r^3*(1-r)^8 +
      2299199/56250*r^4*(1-r)^7 +
      16722701/450000*r^5*(1-r)^6 +
      161741731/7875000*r^6*(1-r)^5 +
      17438327/3150000*r^7*(1-r)^4 +
      3121/225000*r^8*(1-r)^3 +
      308449/18900000*r^9*(1-r)^2 +
      2503351/9450000*r^10*(1-r) +
      5842961/94500000*r^11 := by
    unfold first
    ring
  have e : (0 : ℝ) < r ∨ 0 < 1-r := by
    by_cases h₀ : 0 < r
    · exact Or.inl h₀
    · exact Or.inr (by linarith)
  apply sub_pos.mp
  rw [he]
  rcases e with h₀ | h₀ <;> positivity

set_option maxHeartbeats 2000000 in
theorem last_positive {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) :
    3/200 < last r := by
  have ht : 0 ≤ 1-r := sub_nonneg.mpr hs
  have he : last r - 3/200 =
      371/1000*(1-r)^5 +
      2401/1500*r*(1-r)^4 +
      7157/3000*r^2*(1-r)^3 +
      4189/3000*r^3*(1-r)^2 +
      11/60*r^4*(1-r) +
      1/7000*r^5 := by
    unfold last
    ring
  have e : (0 : ℝ) < r ∨ 0 < 1-r := by
    by_cases h₀ : 0 < r
    · exact Or.inl h₀
    · exact Or.inr (by linarith)
  apply sub_pos.mp
  rw [he]
  rcases e with h₀ | h₀ <;> positivity


theorem first_endpoint {r H b : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1)
    (hH : 1+r^2/3+r^4/5+r^6/7+r^8/9 ≤ H) (hb : b ≤ 307/1000) :
    0 < 2*(H-b)*(1-r*(1/3+b))-1 := by
  have hw := first_positive hr hs
  have hc : 0 ≤ 1-r*(1/3+307/1000) := by linarith
  have ht : 0 ≤ H-b := by
    nlinarith only [hb,hH,sq_nonneg r,sq_nonneg (r^2),sq_nonneg (r^3),sq_nonneg (r^4)]
  have hz : 1-r*(1/3+307/1000) ≤ 1-r*(1/3+b) := by
    linarith only [mul_le_mul_of_nonneg_left hb hr]
  have hm := mul_le_mul (show 1+r^2/3+r^4/5+r^6/7+r^8/9-307/1000 ≤ H-b by
    linarith) hz hc ht
  unfold first at hw
  linarith only [hw,hm]

theorem last_endpoint {r H b : ℝ} (hr : 0 < r) (hs : r ≤ 1)
    (hH : (1-r^2)*H ≤ (1-r^2)*(1+r^2/3+r^4/5)+r^6/7)
    (hb : b ≤ 307/1000) :
    0 < 1-(1-r)*H-b*(2*r+r^2) := by
  have hw := last_positive hr.le hs
  have ht : 0 < r*last r := mul_pos hr (by linarith)
  unfold last at ht
  apply pos_of_mul_pos_right _ (show 0 ≤ 1+r by linarith)
  have hm := mul_le_mul_of_nonneg_right hb (show 0 ≤ (1+r)*(2*r+r^2) by positivity)
  linarith only [ht,hm,hH]

theorem factor {r H b : ℝ}
    (he : 0 < 1-(1-r)*H-b*(2*r+r^2)) (hb : 0 ≤ b) (hr : 0 < r)
    {k : ℝ} (hk : r^2*k=H-1+b*r^2) :
    0 < 2*(H-b)*(H-r*k)-H^2+r^2*k^2 := by
  have hx : 0 < 1-(1-r)*H-b*r^2 := by linarith only [he,mul_nonneg hb hr.le]
  have hu := mul_pos he hx
  apply pos_of_mul_pos_right _ (sq_nonneg r)
  rw [show r^2*(2*(H-b)*(H-r*k)-H^2+r^2*k^2) =
      (r*(H-b)-r^2*k-r*b)*(r*(H-b)-r^2*k+r*b) by ring,hk]
  linarith only [hu]

end CQC.Lift
