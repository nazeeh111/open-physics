import CQC.PlaneSector

/-! Monotonicity of the inverse-Hessian parameter. The signed
integrands are compared after positive constant rescaling. Their
difference factors as a square, even at the crossing point. -/
noncomputable section
namespace CQC.Cover.Plane
open MeasureTheory intervalIntegral CQC.Hidden CQC.MomentLift

def balance (s d t : ℝ) := (1-s*d)*(1/(1-t^2*s)) - 1

theorem balance_integral {s : ℝ} (hs : 0 < s) (ht : s < 1) (d : ℝ) :
    IntervalIntegrable (balance s d) volume 0 1 ∧
      (∫ t in (0:ℝ)..1, balance s d t) = (1-s*d)*f s - 1 := by
  have h0 : (Real.sqrt s)^2 < 1 := by rw [Real.sq_sqrt hs.le]; exact ht
  have a := denom_integrable h0
  have b := integral_H h0
  rw [Real.sq_sqrt hs.le] at a b
  refine ⟨(a.const_mul _).sub intervalIntegrable_const,?_⟩
  unfold balance
  rw [integral_sub (a.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,b,intervalIntegral.integral_const]
  simp [f]

theorem balance_compare {s u t : ℝ} (hs : 0 < s) (hu : s ≤ u) (hu' : u < 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (d : ℝ) :
    (u*(1-s*d)) * balance s d t ≤ (s*(1-u*d)) * balance u d t := by
  have h1 : 0 < 1-t^2*s :=
    sub_pos.mpr ((mul_le_of_le_one_left hs.le (square_mem ht).2).trans_lt (hu.trans_lt hu'))
  have h2 : 0 < 1-t^2*u :=
    sub_pos.mpr ((mul_le_of_le_one_left (hs.le.trans hu) (square_mem ht).2).trans_lt hu')
  have he : (s*(1-u*d)) * balance u d t - (u*(1-s*d)) * balance s d t =
      s*u*(u-s)*(t^2-d)^2/((1-t^2*s)*(1-t^2*u)) := by
    unfold balance
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs.le
    (hs.le.trans hu)) (sub_nonneg.mpr hu)) (sq_nonneg _)) (mul_pos h1 h2).le

theorem delta_mono {s u : ℝ} (hs : 0 < s) (hu : s ≤ u) (ht : u < 1)
    (hd : delta s ≤ 1) : delta s ≤ delta u := by
  have a := hs.trans_le hu
  have b := hu.trans_lt ht
  have hf (t : ℝ) (h : 0 < t) (e : t < 1) : 0 < f t := by
    have h0 := f_mono le_rfl h.le e
    rw [show f 0 = 1 by norm_num [f,H]] at h0
    exact zero_lt_one.trans_le h0
  have h1 := hf s hs b
  have h2 := hf u a ht
  obtain ⟨i,e⟩ := balance_integral hs b (delta s)
  obtain ⟨j,g⟩ := balance_integral a ht (delta s)
  have cmp := intervalIntegral.integral_mono_on zero_le_one
    (i.const_mul (u*(1-s*delta s))) (j.const_mul (s*(1-u*delta s)))
    (fun _ h => balance_compare hs hu ht h _)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,e,g,
    show (1-s*delta s)*f s-1 = 0 by
      rw [delta,mul_div_cancel₀ _ hs.ne',sub_sub_cancel,div_mul_cancel₀ _ h1.ne',sub_self],
    mul_zero] at cmp
  have hp := mul_pos hs (sub_pos.mpr ((mul_le_of_le_one_right a.le hd).trans_lt ht))
  have lb := nonneg_of_mul_nonneg_right cmp hp
  change delta s ≤ (1-1/f u)/u
  rw [le_div_iff₀ a,le_sub_comm,div_le_iff₀ h2]
  linarith only [lb]

end CQC.Cover.Plane
