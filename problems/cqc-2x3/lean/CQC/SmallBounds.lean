import CQC.SmallSlopes
import CQC.SmallRemainder

/-! Pointwise lower price of the quadratic layer and upper price
of the mixed derivative. These bounds hold at all zero coordinates. -/
noncomputable section
namespace CQC.Small.Kernel
open Set

variable {s x z u : ℝ}

theorem difference_from_zero (hs : s ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (hd : x^2+u^2 < 1) :
    value s (x^2) 0 + s*u^2 ≤ value s (x^2) u := by
  have h0 : x^2+(0:ℝ)^2 < 1 := by linarith only [hd,sq_nonneg u]
  have h1 := expand hs (sq_nonneg _) h0 hd
  have h2 := remainder_ge hs (sq_nonneg x) le_rfl hu h0 hd
  have h3 := pure_ge hs le_rfl hu (by norm_num : (0:ℝ)^2 < 1)
    (by linarith only [hd,sq_nonneg x] : u^2 < 1)
  have h4 := le_mul_of_one_le_right (mul_nonneg hs.1 (sq_nonneg (u-0)))
    (major hs le_rfl (by linarith only [hd,sq_nonneg x] : 0+u^2 < 1))
  have he : slope s (x^2) 0 = 0 := by simp [slope]
  rw [he] at h1
  linarith only [h1,h2,h3,h4]

theorem net_lower (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hd : x^2+z^2 < 1) : 3/20+s*(x^2+3/20*z^2) ≤ net s x z := by
  have ha := difference_from_zero hs hx (by rwa [add_comm] : z^2+x^2 < 1)
  have hb := difference_from_zero hs hz (by linarith only [hd,sq_nonneg x] : 0^2+z^2 < 1)
  have he : value s (z^2) 0 = value s 0 z := by simp [value]
  have hf : value s (0^2) 0 = 1 := by simp [value]
  rw [he] at ha
  rw [hf,show (0:ℝ)^2 = 0 by norm_num] at hb
  unfold net pair
  linarith only [ha,hb]

theorem mixed_rate (hs : s ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x)
    (hz : z ≤ 1/5) (hd : x^2+z^2 ≤ 2/25) :
    mixed s x z ≤ (21/10*x)*s^2 := by
  have h := (mul_le_of_le_one_left (add_nonneg (sq_nonneg x) (sq_nonneg z)) hs.2).trans hd
  have ha : 23/25 ≤ 1-s*(x^2+z^2) := by linarith
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23/25) ha 3
  rw [mixed,div_le_iff₀ (pow_pos (lt_of_lt_of_le (by norm_num) ha) 3)]
  have hp := mul_nonneg hx (sq_nonneg s)
  linarith only [mul_le_mul_of_nonneg_right hz hp,mul_le_mul_of_nonneg_left hb hp,hp]

theorem mixed_rate' (hs : s ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z)
    (hx : x ≤ 1/5) (hd : x^2+z^2 ≤ 2/25) :
    mixed s x z ≤ (21/10*z)*s^2 := by
  have he : mixed s x z = mixed s z x := by
    unfold mixed
    rw [add_comm (x^2)]
    ring
  rw [he]
  exact mixed_rate hs hz hx (by rwa [add_comm])

end CQC.Small.Kernel
