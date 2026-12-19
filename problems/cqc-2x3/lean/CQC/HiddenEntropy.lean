import CQC.MomentReal
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Scalar entropy increments along a squared Bloch radius. Values at
zero radius are treated by the derivative of the inverse hyperbolic
tangent at zero. All logarithms here are natural. -/

open MeasureTheory Set CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def f (u : ℝ) := H (Real.sqrt u)

def energy (u : ℝ) := 2*g (Real.sqrt u)

theorem H_slope : H = dslope A 0 := by
  funext t
  by_cases ht : t = 0
  · subst t
    rw [dslope_same,(signed_deriv (by norm_num : (0:ℝ)^2 < 1)).deriv]
    norm_num [H]
  · rw [dslope_of_ne _ ht,slope_def_field]
    simp [H,ht]

theorem cont_H {t : ℝ} (ht : t^2 < 1) : ContinuousAt H t := by
  rw [H_slope]
  by_cases he : t = 0
  · subst t
    exact continuousAt_dslope_same.mpr (signed_deriv ht).differentiableAt
  exact (continuousAt_dslope_of_ne he).mpr (signed_deriv ht).continuousAt

theorem cont_f {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : ContinuousAt f u :=
  (cont_H (show (Real.sqrt u)^2 < 1 by rwa [Real.sq_sqrt hu])).comp
    Real.continuous_sqrt.continuousAt

theorem deriv_g {v : ℝ} (hv : v^2 < 1) : HasDerivAt g (A v) v := by
  have h₁ : 1+v ≠ 0 := by nlinarith
  have h₂ : 1-v ≠ 0 := by nlinarith
  have p := hasDerivAt_id' v
  have r := p.const_add 1
  have s := p.const_sub 1
  convert ((r.mul (r.log h₁)).add (s.mul (s.log h₂))).div_const 2 using 1
  unfold A
  field_simp
  ring

theorem cont_energy {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    ContinuousAt energy u := by
  have hg := deriv_g (by rwa [Real.sq_sqrt hu] : (Real.sqrt u)^2 < 1)
  exact continuousAt_const.mul (hg.continuousAt.comp Real.continuous_sqrt.continuousAt)

theorem deriv_energy {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    HasDerivAt energy (f u) u := by
  have hp := Real.sqrt_pos.mpr hu
  have hg := deriv_g (by rwa [Real.sq_sqrt hu.le] : (Real.sqrt u)^2 < 1)
  convert (hg.comp u ((hasDerivAt_id' u).sqrt hu.ne')).const_mul 2 using 1
  unfold f H
  rw [if_neg hp.ne']
  field_simp
  ring

def layer (p q : ℝ) (t : UnitParam) := q*f (p + t.val*q)

theorem segment {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p + q < 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ p+t*q ∧ p+t*q < 1 :=
  ⟨add_nonneg hp (mul_nonneg ht.1 hq),
    by linarith only [h,mul_le_of_le_one_left hq ht.2]⟩

theorem cont_layer {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p + q < 1) : Continuous (layer p q) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have ht := segment hp hq h t.property
  have hj : Continuous (fun a : UnitParam => p+a.val*q) := by fun_prop
  exact continuousAt_const.mul ((cont_f ht.1 ht.2).comp (f := fun a : UnitParam => p+a.val*q) hj.continuousAt)

theorem integral_layer {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p + q < 1) :
    (∫ t, layer p q t ∂law) = energy (p+q)-energy p := by
  rcases hq.eq_or_lt with e | hq
  · subst q
    simp [layer]
  have hc : ContinuousOn (fun t => energy (p+t*q)) (Icc (0:ℝ) 1) := by
    intro t ht
    have hr := segment hp hq.le h ht
    exact ((cont_energy hr.1 hr.2).comp (f := fun r : ℝ => p+r*q)
      (by fun_prop : ContinuousAt (fun r : ℝ => p+r*q) t)).continuousWithinAt
  have hf : ContinuousOn (fun t : ℝ => q*f (p+t*q)) (Icc (0:ℝ) 1) := by
    intro t ht
    have hr := segment hp hq.le h ht
    have hh := (cont_f hr.1 hr.2).comp (f := fun r : ℝ => p+r*q)
      (by fun_prop : ContinuousAt (fun r : ℝ => p+r*q) t)
    exact (continuousAt_const.mul hh).continuousWithinAt
  have hd : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun t => energy (p+t*q)) (q*f (p+t*q)) t := by
    intro t ht
    have hh : HasDerivAt (fun t : ℝ => p+t*q) q t := by
      simpa using ((hasDerivAt_id' t).mul_const q).const_add p
    have ht' := segment hp hq.le h (Ioo_subset_Icc_self ht)
    have hg := deriv_energy (add_pos_of_nonneg_of_pos hp (mul_pos ht.1 hq)) ht'.2
    rw [mul_comm q]
    exact hg.comp (h := fun r : ℝ => p+r*q) (h₂ := energy) t hh
  unfold layer
  rw [unit_integral (fun t => q*f (p+t*q))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
        (hf.intervalIntegrable_of_Icc zero_le_one)]
  simp

end CQC.Hidden
