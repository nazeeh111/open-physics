import CQC.MomentPower
import Mathlib.Analysis.Calculus.DSlope

/-! Entropy and inverse hyperbolic tangent integrals for signed
coordinates. The quotient at zero in the entropy integrand is assigned
zero. The value at that single point has no effect on its integral. -/

open MeasureTheory Set
noncomputable section
namespace CQC.MomentLift

def g (s : ℝ) :=
  ((1+s)*Real.log (1+s) + (1-s)*Real.log (1-s))/2

def H (s : ℝ) := if s = 0 then 1 else A s/s

def circ (s t : ℝ) := Real.log (1-t^2*s^2)
def density (s t : ℝ) := -circ s t/t^2
def slopeLog (s t : ℝ) := circ s t/t
def radial (s t : ℝ) := slopeLog s t + 2*s*A (t*s)

theorem signed_deriv {s : ℝ} (hs : s^2 < 1) :
    HasDerivAt A (1/(1-s^2)) s := by
  have h1 : 1 + s ≠ 0 := by nlinarith
  have h2 : 1 - s ≠ 0 := by nlinarith
  have h3 : 1 - s^2 ≠ 0 := by linarith
  have hx := hasDerivAt_id' s
  have a := (hx.const_add 1).log h1
  have b := (hx.const_sub 1).log h2
  convert (a.sub b).div_const 2 using 1
  field_simp
  ring

theorem scaled_sq {s t : ℝ} (hs : s^2 < 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (t*s)^2 < 1 := by
  have hu : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) hu).trans_lt hs

theorem scale_A {s t : ℝ} (hs : s^2 < 1) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun w : ℝ => A (w*s)) (1/(1-(t*s)^2)*s) t := by
  have h : HasDerivAt (fun w : ℝ => w*s) s t := by
    simpa using (hasDerivAt_id' t).mul_const s
  exact (signed_deriv (scaled_sq hs ht)).comp t h

theorem circ_deriv {s t : ℝ} (hs : s^2 < 1) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (circ s) (-(2*t*s^2)/(1-t^2*s^2)) t := by
  have h := scaled_sq hs ht
  rw [mul_pow] at h
  have hn : 1-t^2*s^2 ≠ 0 := by linarith
  have hp := (((hasDerivAt_id' t).pow 2).mul_const (s^2)).const_sub 1
  convert hp.log hn using 1
  ring

theorem slope_cont {s : ℝ} (hs : s^2 < 1) :
    ContinuousOn (slopeLog s) (Icc 0 1) := by
  have hq : slopeLog s = dslope (circ s) 0 := by
    funext t
    by_cases ht : t = 0
    · subst t
      rw [dslope_same,(circ_deriv hs (left_mem_Icc.mpr zero_le_one)).deriv]
      simp [slopeLog]
    rw [dslope_of_ne _ ht,slope_def_field]
    simp [slopeLog,circ]
  rw [hq]
  intro t ht
  apply ContinuousAt.continuousWithinAt
  by_cases he : t = 0
  · subst t
    exact continuousAt_dslope_same.mpr (circ_deriv hs ht).differentiableAt
  exact (continuousAt_dslope_of_ne he).mpr (circ_deriv hs ht).continuousAt

theorem radial_cont {s : ℝ} (hs : s^2 < 1) :
    ContinuousOn (radial s) (Icc 0 1) := by
  have h : ContinuousOn (fun t => A (t*s)) (Icc 0 1) :=
    fun t ht => (scale_A hs ht).continuousAt.continuousWithinAt
  exact (slope_cont hs).add (continuousOn_const.mul h)

theorem radial_deriv {s t : ℝ} (hs : s^2 < 1) (ht : t ∈ Ioo 0 1) :
    HasDerivAt (radial s) (density s t) t := by
  have hw := Ioo_subset_Icc_self ht
  have hn := ht.1.ne'
  have hq : 1-t^2*s^2 ≠ 0 := by
    have h := scaled_sq hs hw
    rw [mul_pow] at h
    linarith
  have p := (circ_deriv hs hw).div (hasDerivAt_id' t) hn
  convert p.add ((scale_A hs hw).const_mul (2*s)) using 1
  unfold density
  rw [mul_pow t s]
  field_simp
  ring

theorem denom_integrable {s : ℝ} (hs : s^2 < 1) :
    IntervalIntegrable (fun t : ℝ => 1/(1-t^2*s^2)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
  intro t ht
  have h := scaled_sq hs ht
  rw [mul_pow] at h
  linarith

theorem density_integrable {s : ℝ} (hs : s^2 < 1) :
    IntervalIntegrable (density s) volume 0 1 := by
  refine (denom_integrable hs).mono_fun' ?_ ?_
  · unfold density circ
    exact (by fun_prop : Measurable (fun t : ℝ => -Real.log (1-t^2*s^2)/t^2)).aestronglyMeasurable
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
  have ht' : 0 < t^2 := sq_pos_of_pos ht.1
  have h := scaled_sq hs (Ioc_subset_Icc_self ht)
  rw [mul_pow] at h
  have hp : 0 < 1-t^2*s^2 := by linarith
  have h₀ : Real.log (1-t^2*s^2) ≤ 0 := Real.log_nonpos hp.le
    (by linarith only [mul_nonneg ht'.le (sq_nonneg s)])
  change ‖-Real.log (1-t^2*s^2)/t^2‖ ≤ 1/(1-t^2*s^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (neg_nonneg.mpr h₀) ht'.le)]
  rw [div_le_div_iff₀ ht' hp]
  have hb := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos hp) hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at hb
  linarith only [hb,mul_le_of_le_one_right ht'.le hs.le]

theorem integral_entropy {s : ℝ} (hs : s^2 < 1) :
    (∫ t in (0:ℝ)..1, density s t) = 2*g s := by
  have hp : 1+s ≠ 0 := by nlinarith
  have hn : 1-s ≠ 0 := by nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (radial_cont hs) (fun _ ht => radial_deriv hs ht) (density_integrable hs)]
  simp [radial,slopeLog,circ]
  rw [show 1-s^2=(1+s)*(1-s) by ring,Real.log_mul hp hn]
  unfold g A
  ring

theorem integral_H {s : ℝ} (hs : s^2 < 1) :
    (∫ t in (0:ℝ)..1, 1/(1-t^2*s^2)) = H s := by
  by_cases h : s = 0
  · subst s
    simp [H]
  have hd : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun w : ℝ => A (w*s)/s) (1/(1-t^2*s^2)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hq := (scale_A hs ht).div_const s
    rwa [mul_div_cancel_right₀ _ h,mul_pow t s] at hq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (denom_integrable hs)]
  simp [H,h]

end CQC.MomentLift
