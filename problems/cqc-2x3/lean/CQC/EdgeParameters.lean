import CQC.EdgeMinorant

/-! The sign and scaling choices for the trial at a nearly certain outcome. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

def lam : ℝ := 7/100
def orient (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
def gain (x z : ℝ) := 1/(1+3*lam*|x| *h (z^2))
def trialJ (x z : ℝ) := -3*lam*gain x z*orient x/c
def scale (x z : ℝ) := |x| *z*(coef (x^2) (z^2) + c*h (z^2))
def shift (x z : ℝ) := lam/(|x| *(coef (x^2) (z^2) + c*h (z^2)))

theorem orient_id (x : ℝ) : orient x * x = |x| ∧ orient x ^ 2 = 1 := by
  rcases le_total 0 x with h|h
  · simp [orient,h,abs_of_nonneg h]
  rcases h.eq_or_lt with e|e
  · subst x;norm_num [orient]
  norm_num [orient,not_le.mpr e,abs_of_nonpos h]

structure Biased (x z : ℝ) : Prop where
  large : 1999/2000 ≤ |x|
  disk : x^2+z^2 < 1

variable {x z : ℝ}

theorem Biased.tall (p : Biased x z) : Tall |x| z :=
  ⟨p.large,by rw [sq_abs];exact p.disk⟩

theorem Biased.near (p : Biased x z) : Near (x^2) (z^2) := by
  simpa only [sq_abs] using p.tall.near

theorem Biased.xpos (p : Biased x z) : 0 < |x| := lt_of_lt_of_le (by norm_num) p.large

theorem Biased.radial (p : Biased x z) : 1/3 ≤ h (z^2) ∧ h (z^2) ≤ 167/500 :=
  ⟨(h_small (sq_nonneg _) p.near.high.small).1,h_cap (by linarith only [p.disk,p.near.1])⟩

theorem Biased.price_lower (p : Biased x z) : 14/5 ≤ coef (x^2) (z^2) :=
  coef_cap p.near.1 (sq_nonneg _) p.disk

theorem Biased.multiplier (p : Biased x z) :
    1 ≤ |x| *coef (x^2) (z^2) ∧
    2 ≤ |x| *(coef (x^2) (z^2) + c*h (z^2)) := by
  have a := mul_le_mul p.large p.price_lower (by norm_num) p.xpos.le
  have b : 0 ≤ |x| *(c*h (z^2)) := mul_nonneg p.xpos.le
    (mul_nonneg (by norm_num [c]) (by linarith only [p.radial.1]))
  constructor <;> linarith only [a,b]

theorem Biased.gain_range (p : Biased x z) :
    93/100 ≤ gain x z ∧ gain x z ≤ 9347/10000 := by
  have ht := p.tall.lt
  have hr := p.radial
  have a := mul_le_mul p.large hr.1 (by norm_num) p.xpos.le
  have b := mul_le_mul ht.le hr.2 (by linarith only [hr.1]) zero_le_one
  have hp : 0 < 1+3*lam*|x| *h (z^2) := by unfold lam;linarith only [a]
  rw [gain,le_div_iff₀ hp,div_le_iff₀ hp,lam]
  constructor <;> linarith only [a,b]

theorem Biased.scale_nonzero (p : Biased x z) (hz : z ≠ 0) : scale x z ≠ 0 := by
  rw [scale,mul_right_comm]
  exact mul_ne_zero (ne_of_gt (lt_of_lt_of_le (by norm_num) p.multiplier.2)) hz

theorem Biased.shift_range (p : Biased x z) : 0 ≤ shift x z ∧ shift x z ≤ 1/20 := by
  have e := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) p.multiplier.2
  rw [shift,div_le_iff₀ e]
  exact ⟨div_nonneg (by norm_num [lam]) e.le,by unfold lam;linarith only [p.multiplier.2]⟩

theorem Biased.shift_scale (p : Biased x z) : shift x z*scale x z = lam*z := by
  have e := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) p.multiplier.2
  have eq : scale x z = (|x| *(coef (x^2) (z^2)+c*h (z^2)))*z := by unfold scale;ring
  rw [eq,shift,← mul_assoc,div_mul_cancel₀ _ e.ne']

theorem Biased.squares (p : Biased x z) :
    z^2 ≤ price x z ^ 2 ∧ (scale x z)^2 ≤ (11/10)^2 * price x z ^ 2 := by
  have h1 : 1 ≤ (|x| *coef (x^2) (z^2))^2 := by
    nlinarith only [p.multiplier.1]
  have h2 : coef (x^2) (z^2) + c*h (z^2) ≤ 11/10*coef (x^2) (z^2) := by
    unfold c
    linarith only [p.radial.2,p.price_lower]
  have h3 := pow_le_pow_left₀ (show 0 ≤ coef (x^2) (z^2) + c*h (z^2) by
    unfold c;linarith only [p.radial.1,p.price_lower]) h2 2
  rw [mul_pow,sq_abs] at h1
  unfold price scale
  simp only [mul_pow,sq_abs]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg z)]
  linarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg x) (sq_nonneg z))]

end CQC.Cover.Edge
