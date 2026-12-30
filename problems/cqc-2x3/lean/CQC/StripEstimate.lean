import CQC.StripCapacity
import CQC.StripChord
import CQC.StripEndpoints

/-! Interpolate a fixed-width increment on the entire interval of
allowed squared biases. The second interpolation shortens the width,
including zero. This step uses no floating-point approximation. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.Entropy CQC.Hidden CQC.Cover.Boundary
open CQC.Cover.Physical CQC.Cover.Physical.Bloch Set
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3600000

theorem fixed_increment {b : ℝ} (hl : 851/2000 ≤ b) (hr : b ≤ 851/1000) :
    energy (b+149/1000) - energy b ≤ (100/91*Real.log 2) * b * (1149/2000) := by
  have c := jump_convex (l := 851/2000) (r := 851/1000) (u := 149/1000)
    (by norm_num) (by norm_num) (by norm_num)
  have k := below_line (a := (100/91*Real.log 2)*(1149/2000)) (b := 0) c
    (show (851/2000:ℝ) ∈ Icc (851/2000) (851/1000) by constructor <;> norm_num)
    (show (851/1000:ℝ) ∈ Icc (851/2000) (851/1000) by constructor <;> norm_num)
    (by linarith only [left_jump])
    (by
      rw [show (851/1000:ℝ)+149/1000 = 1 by norm_num]
      linarith only [right_jump]) hl hr
  linarith only [k]

theorem shorter_increment {b r : ℝ}
    (hl : 851/2000 ≤ b) (hs : b ≤ r) (hr : r ≤ 1) (hu : r ≤ b+149/1000) :
    energy r - energy b ≤ (100/91*Real.log 2)*b*r := by
  have hb : 0 ≤ b := by linarith only [hl]
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rcases le_total b (851/1000) with h|h
  · have m : (100/91*Real.log 2)*b*(1149/2000) ≤
        (100/91*Real.log 2)*b*(b+149/1000) :=
      mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)
    have g := below_line (a := (100/91*Real.log 2)*b) (b := energy b) energy_convex
      (show b ∈ Icc (0:ℝ) 1 from ⟨hb,hs.trans hr⟩)
      (show b+149/1000 ∈ Icc (0:ℝ) 1 from ⟨by positivity,by linarith only [h]⟩)
      (le_add_of_nonneg_left (by positivity))
      (by linarith only [fixed_increment hl h,m]) hs hu
    linarith only [g]
  have u := energy_mono (hb.trans hs) hr le_rfl
  have v := energy_mono (by norm_num : (0:ℝ) ≤ 851/1000) h (hs.trans hr)
  have m : (100/91*Real.log 2)*(851/1000)*(1149/2000) ≤
      (100/91*Real.log 2)*b*r := by
    rw [mul_assoc,mul_assoc (100/91*Real.log 2) b]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h (by linarith only [h,hs]) (by norm_num) hb) (by positivity)
  linarith only [u,v,right_jump,m]

theorem scaled_capacity {Q R : Setting} {M : Mat AB}
    (hp : unbiased Q.first R.first) (hs : State M)
    (hd : 851/1000 ≤ mean (bornTable Q M)^2 + mean (bornTable R M)^2)
    (ho : mean (bornTable Q M)^2 ≤ mean (bornTable R M)^2) :
    mutualBits (bornTable R M) ≤
      50/91 * mean (bornTable R M)^2 * (1 - mean (bornTable Q M)^2) := by
  have hm := mean_bound hp hs
  rw [sum_means] at hm
  have k := shorter_increment (b := mean (bornTable R M)^2) (r := 1-mean (bornTable Q M)^2)
    (by linarith only [hd,ho]) (by linarith only [hm]) (sub_le_self _ (sq_nonneg _))
    (by linarith only [hd])
  apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [capacity hp hs,k]

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.fixed_increment
#print axioms CQC.Cover.Readout.shorter_increment
#print axioms CQC.Cover.Readout.scaled_capacity
