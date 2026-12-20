import CQC.TwinPencil
import Mathlib.Tactic.FieldSimp

/-! Two-block reduction. The inputs isolate the classical chain rule and
the concave-denominator bound for the two-coordinate entropy. -/

noncomputable section
namespace CQC.Twin

def mix (p a b : ℝ) : ℝ := p*a+(1-p)*b

theorem mix_nonneg {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix p a b :=
  add_nonneg (mul_nonneg hp ha) (mul_nonneg (sub_nonneg.mpr hp') hb)

theorem two_blocks {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < mix p a b := by
  rcases eq_or_lt_of_le hp with e|e
  · simpa [mix,← e] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos e ha) (mul_nonneg (sub_nonneg.mpr hp') hb.le)

theorem weighted_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y p : ℝ) :
    mix p (x^2/a) (y^2/b) * mix p a b - (mix p x y)^2 =
      p*(1-p)*(b*x-a*y)^2/(a*b) := by
  unfold mix
  field_simp
  ring

theorem mixed_cauchy {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : ℝ) :
    (mix p x y)^2/mix p a b ≤ mix p (x^2/a) (y^2/b) := by
  rw [div_le_iff₀ (two_blocks hp hp' ha hb),← sub_nonneg,weighted_identity ha hb]
  have hq := sub_nonneg.mpr hp'
  positivity

theorem direct_gain {a b p L s t w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : mix p a b ≤ L)
    (hs : w^2 ≤ (mix p s t)^2) :
    w^2/L ≤ mix p (s^2/a) (t^2/b) := by
  have hm := two_blocks hp hp' ha hb
  exact (div_le_div_of_nonneg_left (sq_nonneg w) hm hc).trans
    ((div_le_div_of_nonneg_right hs hm.le).trans (mixed_cauchy ha hb hp hp' s t))

theorem direct_sum {a b p L s t w G G₀ G₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : mix p a b ≤ L)
    (hs : w^2 ≤ (mix p s t)^2)
    (hG : mix p (s^2/a) (t^2/b)-w^2/L ≤ 2*(G-mix p G₀ G₁))
    (h₀ : 0 ≤ G₀) (h₁ : 0 ≤ G₁) :
    0 ≤ mix p G₀ G₁ ∧ mix p G₀ G₁ ≤ G := by
  exact ⟨mix_nonneg hp hp' h₀ h₁, by linarith only [hG,direct_gain ha hb hp hp' hc hs]⟩

theorem equal_readout (p x z z' : ℝ) :
    (mix p x x*mix p z z')^2 = (mix p (x*z) (x*z'))^2 := by
  unfold mix
  ring

theorem covariance (p x y z w : ℝ) :
    mix p (x*z) (y*w) - mix p x y*mix p z w =
      p*(1-p)*(x-y)*(z-w) := by
  unfold mix
  ring

theorem cov_test {p x y z w : ℝ}
    (h : 0 ≤ mix p x y*mix p z w*(p*(1-p)*(x-y)*(z-w))) :
    (mix p x y*mix p z w)^2 ≤ (mix p (x*z) (y*w))^2 := by
  rw [← covariance] at h
  linarith only [h,sq_nonneg (mix p (x*z) (y*w) - mix p x y*mix p z w)]

theorem shrink {p x y z w : ℝ} (h : (mix p x y*mix p z w)^2 ≤ (mix p (x*z) (y*w))^2)
    (r : ℝ) :
    (mix p (r*x) (r*y)*mix p (r*z) (r*w))^2 ≤
     (mix p (r*x*(r*z)) (r*y*(r*w)))^2 := by
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ r^4 by positivity)
  unfold mix at *
  linarith only [ht]

end CQC.Twin
