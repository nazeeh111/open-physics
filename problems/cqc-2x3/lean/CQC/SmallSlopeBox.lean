import CQC.SmallIntegrals
import CQC.SmallMoment
import CQC.TrialMoments
import CQC.MomentCost

/-! Bounds on the two independent parameters in each order.
At the origin the lower endpoint for l is attained. -/
noncomputable section
namespace CQC.Small
open CQC.Testing CQC.Testing.Trial CQC.MomentLift CQC.Small.Kernel

theorem priced_slope {z : ℝ} (hz : z^2 ≤ 1/25) :
    1 ≤ 3*d z ∧ 3*d z ≤ 41/40 := by
  by_cases h : z = 0
  · subst z; norm_num [d]
  have hd : 0+z^2 < 1 := by linarith
  have hv := mean_value le_rfl hd
  rw [zero_add,slope_abs] at hv
  have h0 := (mean_const 1).add (mean_one.times (z^2))
  have low : 1+1/3*z^2 ≤ H z := by
    apply h0.mono hv
    intro s hs
    dsimp only [id,value]
    rw [zero_add]
    have ha := (mul_le_of_le_one_left (sq_nonneg z) hs.2).trans hz
    rw [le_div_iff₀ (by linarith : 0 < 1-s*z^2)]
    linarith only [sq_nonneg (s*z^2)]
  have high : H z ≤ 1+1/3*z^2+1/5*(25/24*z^4) := by
    apply hv.mono (h0.add (mean_two.times (25/24*z^4)))
    intro s hs
    dsimp only [id,value]
    rw [zero_add]
    have ha := (mul_le_of_le_one_left (sq_nonneg z) hs.2).trans hz
    rw [div_le_iff₀ (by linarith : 0 < 1-s*z^2)]
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (s*z^2))]
  rw [d,if_neg h,← mul_div_assoc,le_div_iff₀ (sq_pos_of_ne_zero h),
    div_le_iff₀ (sq_pos_of_ne_zero h)]
  constructor <;> linarith only [low,high,mul_le_mul_of_nonneg_left hz (sq_nonneg z)]

end CQC.Small

namespace CQC.Cover.Physical.Bloch
open CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem params_box {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    MomentCost.box (3*d z) (MomentLift.gamma x z) ∧ x^2/5 ≤ MomentLift.gamma x z := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,show (1/5:ℝ)^2 = 1/25 by norm_num] at h
  obtain ⟨a,b⟩ := Small.priced_slope h
  obtain ⟨c,e,_⟩ := lift_bound hp hi hx hz
  exact ⟨⟨a,b,(div_nonneg (sq_nonneg _) (by norm_num)).trans c,e⟩,c⟩

end CQC.Cover.Physical.Bloch
