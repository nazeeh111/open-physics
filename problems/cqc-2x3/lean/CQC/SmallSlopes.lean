import CQC.SmallKernel

/-! Two-sided estimates on the slope multipliers before integration.
The polynomial tail bounds are uniform on the full small square. -/
noncomputable section
namespace CQC.Small.Kernel
open Set

def factor (s a : ℝ) := 2*s*(1/(1-s*a))^2

theorem reciprocal_low {a : ℝ} (ha : a < 1) : 1+2*a ≤ (1/(1-a))^2 := by
  have hd := sub_pos.mpr ha
  rw [div_pow,one_pow,le_div_iff₀ (sq_pos_of_pos hd)]
  linarith only [mul_nonneg (sq_nonneg a) (show 0 ≤ 3-2*a by linarith)]

theorem reciprocal_high {a : ℝ} (ha : a ≤ 2/25) :
    (1/(1-a))^2 ≤ 1+2*a+7/2*a^2 := by
  have hd : 0 < 1-a := by linarith
  rw [div_pow,one_pow,div_le_iff₀ (sq_pos_of_pos hd)]
  linarith only [mul_nonneg (sq_nonneg a) (show 0 ≤ 1-10*a+7*a^2 by nlinarith)]

theorem factor_range {s a : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : a ≤ 2/25) :
    2*s+4*a*s^2 ≤ factor s a ∧
    factor s a ≤ 2*s+4*a*s^2+7*(2/25)^2*s^3 := by
  have hsa := (mul_le_of_le_one_left ha hs.2).trans hb
  have h0 := hs.1
  have h2 : 0 ≤ 2*s := by positivity
  unfold factor
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (reciprocal_low (by linarith : s*a < 1)) h2]
  linarith only [mul_le_mul_of_nonneg_left (reciprocal_high hsa) h2,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hb 2) (show 0 ≤ s^3 by positivity)]

theorem factor_order {s a b : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) : factor s a ≤ factor s b := by
  have h := sub_pos.mpr ((mul_le_of_le_one_left (ha.trans hab) hs.2).trans_lt hb)
  have he := sub_le_sub_left (mul_le_mul_of_nonneg_left hab hs.1) 1
  have hp := one_div_pos.mpr (h.trans_le he)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le (one_div_le_one_div_of_le h he) 2) (mul_nonneg (by norm_num) hs.1)

theorem slope_eq (s b x : ℝ) : slope s b x = x*factor s (b+x^2) := by
  unfold slope factor value
  ring

theorem slope_u {s x z : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hx1 : x^2 ≤ 1/25) (hz1 : z^2 ≤ 1/25) :
    x*(2*s) ≤ slope s (z^2) x ∧
    slope s (z^2) x ≤ x*(2*s+4*(2/25)*s^2+7*(2/25)^2*s^3) := by
  have ha := add_nonneg (sq_nonneg z) (sq_nonneg x)
  have hb : z^2+x^2 ≤ 2/25 := by linarith only [hx1,hz1]
  obtain ⟨a,b⟩ := factor_range hs ha hb
  rw [slope_eq]
  constructor
  · exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans a) hx
  apply mul_le_mul_of_nonneg_left _ hx
  linarith only [b,mul_le_mul_of_nonneg_right hb (sq_nonneg s)]

theorem slope_v {s x z : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hx1 : x^2 ≤ 1/25) (hz1 : z^2 ≤ 1/25) :
    z*(3/10*s) ≤ slope s (x^2) z - 17/20*slope s 0 z ∧
    slope s (x^2) z - 17/20*slope s 0 z ≤
      z*(3/10*s+4*(23/500)*s^2+7*(2/25)^2*s^3) := by
  have ha := add_nonneg (sq_nonneg x) (sq_nonneg z)
  have hb : x^2+z^2 ≤ 2/25 := by linarith only [hx1,hz1]
  have hc := (factor_range hs (sq_nonneg z) (by linarith : z^2 ≤ 2/25)).1
  have hd := (factor_range hs ha hb).2
  have he := factor_order hs (sq_nonneg z) (le_add_of_nonneg_left (sq_nonneg x))
    (by linarith : x^2+z^2 < 1)
  rw [slope_eq,slope_eq,zero_add,mul_left_comm (17/20:ℝ),← mul_sub]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hz
    linarith only [he,hc,mul_nonneg (sq_nonneg z) (sq_nonneg s)]
  apply mul_le_mul_of_nonneg_left _ hz
  linarith only [hd,hc,mul_le_mul_of_nonneg_right hx1 (sq_nonneg s),
    mul_le_mul_of_nonneg_right hz1 (sq_nonneg s)]

end CQC.Small.Kernel
