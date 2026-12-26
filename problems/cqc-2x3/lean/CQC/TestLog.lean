import CQC.Fisher
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Scalar primitives for the testing calculation. The subtractions
at infinity are made before integration, so all terms used separately
are integrable. -/
noncomputable section
namespace CQC.Testing
open Real Set Filter Topology MeasureTheory

def compensation (a s : ℝ) := log (1+s) - log (a+s) + (a-1)/(1+s)
def primitive (a s : ℝ) := (a+s)*(log (1+s) - log (a+s))

theorem ratio_tendsto (a b : ℝ) : Tendsto (fun s : ℝ => (a+s)/(b+s)) atTop (𝓝 1) := by
  have h (c : ℝ) : Tendsto (fun s : ℝ => c/s + 1) atTop (𝓝 ((0:ℝ)+1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  have e := (h a).div (h b) (by norm_num)
  rw [zero_add,div_one] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have e1 (c : ℝ) : c/s+1 = (c+s)/s := by field_simp
  rw [Pi.div_apply,e1,e1,div_div_div_cancel_right₀ hs.ne']

theorem log_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun s : ℝ => log (a+s) - log (b+s)) atTop (𝓝 0) := by
  have e := (ratio_tendsto a b).log one_ne_zero
  rw [Real.log_one] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  exact log_div (by positivity) (by positivity)

theorem primitive_bounds {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    (a+s)/(1+s)*(1-a) ≤ primitive a s ∧ primitive a s ≤ 1-a := by
  have h1 : 0 < 1+s := by positivity
  have h2 := add_pos_of_pos_of_nonneg ha hs
  have l := log_le_sub_one_of_pos (div_pos h2 h1)
  have u := log_le_sub_one_of_pos (div_pos h1 h2)
  rw [log_div h2.ne' h1.ne',le_sub_iff_add_le,le_div_iff₀ h1] at l
  rw [log_div h1.ne' h2.ne',le_sub_iff_add_le,le_div_iff₀ h2] at u
  unfold primitive
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ h1]
    linarith only [mul_le_mul_of_nonneg_left l h2.le]
  linarith only [u]

theorem primitive_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (primitive a) atTop (𝓝 (1-a)) := by
  have lo := (ratio_tendsto a 1).mul_const (1-a)
  rw [one_mul] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs using (primitive_bounds ha hs).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs using (primitive_bounds ha hs).2

theorem compensation_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (compensation a) (Ioi 0) ∧
    (∫ s in Ioi 0, compensation a s) = a*log a - a + 1 := by
  have h (s : ℝ) (hs : s ∈ Ici 0) : HasDerivAt (primitive a) (compensation a s) s := by
    have h0 : 0 ≤ s := hs
    have h1 : 0 < 1+s := by positivity
    have h2 : 0 < a+s := by positivity
    have d := hasDerivAt_id' s
    apply ((d.const_add a).mul (((d.const_add 1).log h1.ne').sub
      ((d.const_add a).log h2.ne'))).congr_deriv
    unfold compensation
    field_simp
    ring
  have hp (s : ℝ) (hs : s ∈ Ioi 0) : 0 ≤ compensation a s := by
    have h0 : 0 < s := hs
    have h1 : 0 < 1+s := by positivity
    have h2 : 0 < a+s := by positivity
    have l := log_le_sub_one_of_pos (div_pos h2 h1)
    rw [log_div h2.ne' h1.ne',le_sub_iff_add_le,le_div_iff₀ h1] at l
    rw [compensation,add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ h1]
    linarith only [l]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' h hp (primitive_limit ha),?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' h hp (primitive_limit ha),primitive,add_zero,
    add_zero,log_one]
  ring

def pairKernel (a b s : ℝ) := 1/((a+s)*(b+s))

theorem pair_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (pairKernel a b) (Ioi 0) ∧
    (∫ s in Ioi 0, pairKernel a b s) = 1/Fisher.logMean a b := by
  have hp (s : ℝ) (hs : s ∈ Ioi 0) : 0 ≤ pairKernel a b s := by
    have : 0 < s := hs
    unfold pairKernel
    positivity
  rw [Fisher.logMean,if_neg (not_or.mpr ⟨ha.ne',hb.ne'⟩)]
  by_cases he : a = b
  · rw [if_pos he]
    subst b
    have h (s : ℝ) (hs : s ∈ Ici 0) :
        HasDerivAt (fun t => -(a+t)⁻¹) (pairKernel a a s) s := by
      have h1 := add_pos_of_pos_of_nonneg ha (show 0 ≤ s from hs)
      apply ((((hasDerivAt_id' s).const_add a).inv h1.ne').neg).congr_deriv
      simp only [pairKernel,pow_two,neg_div,neg_neg]
    have hu : Tendsto (fun s : ℝ => a+s) atTop atTop :=
      tendsto_atTop_mono (fun t => le_add_of_nonneg_left ha.le) tendsto_id
    have ht := hu.inv_tendsto_atTop.neg
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' h hp ht,?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' h hp ht]
    simp
  rw [if_neg he]
  have h (s : ℝ) (hs : s ∈ Ici 0) :
      HasDerivAt (fun t => (log (b+t)-log (a+t))/(a-b)) (pairKernel a b s) s := by
    have h0 : 0 ≤ s := hs
    have h1 : 0 < a+s := by positivity
    have h2 : 0 < b+s := by positivity
    have he' := sub_ne_zero.mpr he
    have d := hasDerivAt_id' s
    apply ((((d.const_add b).log h2.ne').sub ((d.const_add a).log h1.ne')).div_const
      (a-b)).congr_deriv
    unfold pairKernel
    field_simp
    ring
  have ht := (log_difference hb ha).div_const (a-b)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' h hp ht,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' h hp ht]
  simp only [zero_div,zero_sub,add_zero,one_div,inv_div,← neg_div,neg_sub]

end CQC.Testing
