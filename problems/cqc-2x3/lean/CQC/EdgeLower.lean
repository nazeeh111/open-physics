import CQC.EdgeProfile

/-! A positive lower bound valid even away from the cap. Removing the low radial summand leaves a nonnegative mixed difference. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

theorem reciprocal_shift {r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (h : r+y < 1) :
    r/(1-y)^2 + (1/(1-r)-1-r) ≤ 1/(1-(r+y))-1/(1-y) := by
  have ha : 0 < 1-y := by linarith
  have hb : 0 < 1-r := by linarith
  have hd : 0 < 1-(r+y) := by linarith
  have e : 1/(1-r)-1-r = r^2/(1-r) := by field_simp;ring
  have f : 1/(1-(r+y))-1/(1-y) =
      r/(1-y)^2 + r^2/((1-y)^2*(1-(r+y))) := by field_simp;ring
  rw [e,f]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    ((mul_le_of_le_one_left hd.le (by nlinarith only [hy,ha] : (1-y)^2 ≤ 1)).trans
      (by linarith only [hy])))

theorem shifted_value {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) (q : UnitParam) :
    s*value 0 1 t q + (value 0 0 s q - 1 - s*q.val^2) ≤
      value 0 0 (s+t) q - value 0 0 t q := by
  have d : s*q.val^2 + t*q.val^2 < 1 := by
    rw [← add_mul]; exact (mul_le_of_le_one_right (add_nonneg hs ht) (small_sq q)).trans_lt hd
  have e := reciprocal_shift (mul_nonneg hs (sq_nonneg _)) (mul_nonneg ht (sq_nonneg _)) d
  norm_num only [value,add_mul,← mul_div_assoc,Nat.zero_add,Nat.mul_zero,
    Nat.mul_one,Nat.add_zero,pow_zero,pow_one] at *
  exact e

theorem shifted_f {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) :
    s*moment 0 1 t + (f s - 1 - s*(1/3)) ≤ f (s+t) - f t := by
  have it := compact_int (value_cont 0 1 (show t < 1 by linarith))
  have is' := compact_int (value_cont 0 0 (show s < 1 by linarith))
  have ia := compact_int (value_cont 0 0 hd)
  have ib := compact_int (value_cont 0 0 (show t < 1 by linarith))
  have iq : Integrable (fun q : UnitParam => q.val^2) law :=
    compact_int (continuous_subtype_val.pow _)
  have e := integral_mono ((it.const_mul s).add
    ((is'.sub (integrable_const (1:ℝ))).sub (iq.const_mul s))) (ia.sub ib)
    (shifted_value hs ht hd)
  simp only [Pi.sub_apply,Pi.add_apply] at e
  have i1 : Integrable (fun q => value 0 0 s q - 1) law := is'.sub (integrable_const _)
  have i2 : Integrable (fun q => value 0 0 s q - 1 - s*q.val^2) law := i1.sub (iq.const_mul _)
  rw [integral_add (it.const_mul _) i2,
    integral_sub i1 (iq.const_mul _),
    integral_sub is' (integrable_const _),integral_sub ia ib,integral_const_mul,
    integral_const_mul,unit_power] at e
  rw [← moment_f hs (by linarith),← moment_f (add_nonneg hs ht) hd,
    ← moment_f ht (by linarith)]
  norm_num [moment] at e ⊢
  exact e

theorem h_int {t : ℝ} (ht : 0 ≤ t) (hd : t < 1) :
    Integrable (fun θ => moment 0 1 (arg 0 t θ)) law := by
  have i := term_int 1 (s := 0) le_rfl ht (by simpa using hd) 1 0
  unfold term at i
  simpa only [arg,zero_add,mul_zero,mul_one,add_zero,pow_one] using i

theorem h_average {t : ℝ} (ht : 0 ≤ t) (hd : t < 1) :
    (∫ θ, moment 0 1 (arg 0 t θ) ∂law) = h t := by
  rcases ht.eq_or_lt with e|e
  · subst t
    have h0 : moment 0 1 0 = moment 2 0 0 := by simp [moment,value]
    simp [arg,h,h0]
  have ht' (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : z*t < 1 :=
    (mul_le_of_le_one_left ht hz.2).trans_lt hd
  have hc : ContinuousOn (fun z => t*moment 0 1 (z*t)) (Icc (0:ℝ) 1) := by
    intro z hz
    exact (continuousAt_const.mul ((moment_cont 0 1 (ht' z hz)).comp
      (f := fun a => a*t) (by fun_prop))).continuousWithinAt
  have hdv (z : ℝ) (hz : z ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun y => moment 0 0 (y*t))
      (t*moment 0 1 (z*t)) z := by
    rw [uIcc_of_le zero_le_one] at hz
    apply ((moment_deriv 0 0 (ht' z hz)).comp z ((hasDerivAt_id' z).mul_const t)).congr_deriv
    simp [mul_comm t]
  apply mul_left_cancel₀ e.ne'
  simp only [arg,zero_add]
  rw [← integral_const_mul,unit_integral (fun z => t*moment 0 1 (z*t)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdv (hc.intervalIntegrable_of_Icc zero_le_one),
    one_mul,zero_mul,moment_f ht hd,moment_f le_rfl zero_lt_one,f_decomp ht hd]
  simp [f,H]

theorem coef_lower {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hd : s+t < 1) :
    h s - c/3 ≤ coef s t := by
  have ht' : t < 1 := by linarith
  have hq : ∀ θ : UnitParam, s*moment 0 1 (arg 0 t θ) + (f s - 1 - s*(1/3)) ≤
      moment 0 0 (arg s t θ) - moment 0 0 (arg 0 t θ) := by
    intro θ
    have h1 := mul_nonneg θ.property.1 ht
    have h2 := (arg_up (s := s) ht θ).trans_lt hd
    simp only [arg,zero_add]
    rw [moment_f (add_nonneg hs.le h1) h2, moment_f h1 (by unfold arg at h2;linarith)]
    exact shifted_f hs.le h1 h2
  have i := h_int ht ht'
  have a := J_int hs.le ht hd
  have b := J_int (s := 0) le_rfl ht (by simpa using ht')
  have e := integral_mono ((i.const_mul s).add (integrable_const _)) (a.sub b) hq
  simp only [Pi.add_apply,Pi.sub_apply] at e
  have const (p : ℝ) : (∫ _ : UnitParam, p ∂law) = p := by simp
  rw [integral_add (i.const_mul _) (integrable_const _),integral_const_mul,h_average ht ht',
    integral_sub a b,← J_eq,← J_eq,const] at e
  rw [f_decomp hs.le (by linarith)] at e
  have h3 : 1/3 ≤ h t := by
    have r := moment_lower 2 0 ht ht'
    norm_num at r
    exact r
  rw [coef,base,le_div_iff₀ hs,c]
  linarith only [e,mul_le_mul_of_nonneg_left h3 hs.le]

end CQC.Cover.Edge
