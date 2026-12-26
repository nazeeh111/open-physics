import CQC.TrialAverage
import CQC.MomentEntropy

/-! Moments of the reciprocal of the affine interpolation. The
second moment at zero is evaluated before any cancellation. -/
noncomputable section
namespace CQC.Testing.Trial
open Set CQC.MomentLift

def d (z : ℝ) := if z = 0 then 1/3 else (H z-1)/z^2
def e (z : ℝ) := (H z/3-d z)/z

theorem den_pos {z r : ℝ} (hz : z^2 < 1) (hr : r ∈ Icc (-1:ℝ) 1) :
    0 < 1+r*z := by
  nlinarith only [hz,mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1),
    sq_nonneg (r+z)]

theorem avg_recip {z : ℝ} (hz : z^2 < 1) :
    Avg (fun r => 1/(1+r*z)) (H z) := by
  by_cases h : z = 0
  · subst z
    simpa [H] using avg_const 1
  have hc : ContinuousOn (fun r => 1/(1+r*z)) (Icc (-1:ℝ) 1) :=
    continuousOn_const.div (by fun_prop) (fun _ hr => (den_pos hz hr).ne')
  have hi := on_unit hc
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => Real.log (1+parameter u*z)/(2*z)) (1/(1+parameter t*z)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have ha := (den_pos hz (parameter_mem ht)).ne'
    apply ((((parameter_deriv t).mul_const z).const_add 1).log ha |>.div_const (2*z)).congr_deriv
    field_simp
    ring
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,H,if_neg h,CQC.A]
  norm_num [parameter,← sub_eq_add_neg]
  ring

theorem avg_step {z a b : ℝ} {f : ℝ → ℝ} (hz : z^2 < 1) (h : z ≠ 0)
    (hf : ContinuousOn f (Icc (-1:ℝ) 1)) (ha : Avg f a)
    (hb : Avg (fun r => f r/(1+r*z)) b) :
    Avg (fun r => r*f r/(1+r*z)) ((a-b)/z) := by
  apply ((ha.sub hb).smul z⁻¹).on_interval
  · exact (continuousOn_id.mul hf).div (by fun_prop) (fun _ hr => (den_pos hz hr).ne')
  · intro r hr
    have hn := (den_pos hz hr).ne'
    field_simp
    ring
  ring

theorem avg_r {z : ℝ} (hz : z^2 < 1) :
    Avg (fun r => r/(1+r*z)) (-z*d z) := by
  by_cases h : z = 0
  · subst z
    simpa using avg_first
  apply (avg_step hz h continuousOn_const (avg_const 1) (avg_recip hz)).replace
  · intro r
    rw [mul_one]
  rw [d,if_neg h]
  field_simp
  ring

theorem avg_rr {z : ℝ} (hz : z^2 < 1) :
    Avg (fun r => r^2/(1+r*z)) (d z) := by
  by_cases h : z = 0
  · subst z
    simpa [d] using avg_second
  apply (avg_step hz h (by fun_prop) avg_first (avg_r hz)).replace
  · intro r; rw [sq]
  field_simp

def second (r : ℝ) := r^2-1/3

theorem avg_second_zero : Avg second 0 :=
  (avg_second.sub (avg_const (1/3))).replace (fun _ => rfl) (sub_self _)

theorem avg_cross {z : ℝ} (hz : z^2 < 1) :
    Avg (fun r => r*second r/(1+r*z)) (e z) := by
  by_cases h : z = 0
  · subst z
    apply (avg_third.sub (avg_first.smul (1/3))).replace
    · intro r; simp [second]; ring
    simp [e]
  have hb : Avg (fun r => second r/(1+r*z)) (d z-H z/3) := by
    apply ((avg_rr hz).sub ((avg_recip hz).smul (1/3))).replace
    · intro r; unfold second; ring
    ring
  apply (avg_step hz h (by unfold second; fun_prop) avg_second_zero hb).replace (fun _ => rfl)
  unfold e
  ring

end CQC.Testing.Trial
