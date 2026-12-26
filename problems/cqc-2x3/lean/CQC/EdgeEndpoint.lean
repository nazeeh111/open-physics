import CQC.EdgeChord
import CQC.EdgeLog

/-! Interpolation from the limiting binary entropy at radius one. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

theorem loss_top {s : ℝ} (hs : 0 < s) (hd : s < 1) :
    energy 1-energy s ≤ (1-Real.sqrt s)*(1+Real.log (4/(1-s))) := by
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr2 : r^2 = s := Real.sq_sqrt hs.le
  have h1 : r < 1 := by nlinarith only [hd,hr2]
  have ha : 0 < 1+r := by linarith
  have hb := sub_pos.mpr h1
  have h2 := sub_pos.mpr hd
  have u := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2/(1+r))
  have hu : (1+r)*Real.log (2/(1+r)) ≤ 1-r := by
    apply le_trans (mul_le_mul_of_nonneg_left u ha.le)
    rw [mul_sub,mul_div_cancel₀ _ ha.ne']
    linarith
  have w : 2/(1-r) ≤ 4/(1-s) := by
    rw [div_le_div_iff₀ hb h2]
    linarith only [sq_nonneg (1-r),hr2]
  have hw := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) w) hb.le
  rw [Real.log_div (by norm_num) ha.ne'] at hu
  rw [Real.log_div (by norm_num) hb.ne'] at hw
  have e1 : energy 1 = 2*Real.log 2 := by norm_num [energy,g]
  have e2 : energy s = (1+r)*Real.log (1+r)+(1-r)*Real.log (1-r) := by
    unfold energy g r
    ring
  rw [e1,e2]
  change _ ≤ (1-r)*(1+Real.log (4/(1-s)))
  linarith only [hu,hw]

theorem log_pos {s : ℝ} (hs : 0 ≤ s) (hd : s < 1) : 0 ≤ Real.log (4/(1-s)) :=
  Real.log_nonneg ((one_le_div (sub_pos.mpr hd)).mpr (by linarith))

theorem endpoint_bounds {s m : ℝ} (hm : 0 < m) (hs : m ≤ s) (hd : s < 1) :
    f s ≤ Real.log (4/(1-s))/(2*m) ∧
    (energy 1-energy s)/(1-s) ≤ (Real.log (4/(1-s))+1)/(2*m) := by
  have hs0 := hm.trans_le hs
  have hsq := Real.sq_sqrt hs0.le
  have hr : s ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hr1 : Real.sqrt s < 1 := by nlinarith
  have h2 := sub_pos.mpr hd
  have hp := log_pos hs0.le hd
  constructor
  · have ht : (1+Real.sqrt s)/(1-Real.sqrt s) ≤ 4/(1-s) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hr1) h2]
      have he : 1-s = (1-Real.sqrt s)*(1+Real.sqrt s) := by linarith
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left
        (show (1+Real.sqrt s)^2 ≤ 4 by nlinarith [Real.sqrt_nonneg s]) (sub_pos.mpr hr1).le]
    have hl := Real.log_le_log (div_pos (by positivity) (sub_pos.mpr hr1)) ht
    rw [← f_log hs0 hd] at hl
    have hf : 0 ≤ f s := by
      rw [← moment_f hs0.le hd]
      exact integral_nonneg (value_nonneg _ _ hd)
    rw [le_div_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_right (hs.trans hr) hf]
  · rw [div_le_div_iff₀ h2 (by positivity)]
    have e : (1-Real.sqrt s)*(2*m) ≤ 1-s := by
      linarith only [hs,hr,hd,hsq,mul_nonneg (sub_pos.mpr hr1).le
        (show 0 ≤ 1+Real.sqrt s - 2*m by linarith)]
    linarith only [mul_le_mul_of_nonneg_right (loss_top hs0 hd) (show 0 ≤ 2*m by positivity),
      mul_le_mul_of_nonneg_left e (show 0 ≤ 1+Real.log (4/(1-s)) by positivity)]

theorem J_upper {s t m : ℝ} (hm : 0 < m) (hs : m ≤ s) (ht : 0 ≤ t)
    (hd : s+t < 1) :
    J s t ≤ (Real.log (4/(1-s)) + t/(1-s))/(2*m) := by
  have hs0 := hm.trans_le hs
  have hs1 : s < 1 := by linarith
  obtain ⟨a,b⟩ := endpoint_bounds hm hs hs1
  have hi := div_nonneg ht (sub_pos.mpr hs1).le
  have hj : 0 ≤ 1-t/(1-s) := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hs1)).mpr (by linarith))
  exact (J_top hs0.le ht hd).trans ((add_le_add (mul_le_mul_of_nonneg_left a hj)
    (mul_le_mul_of_nonneg_left b hi)).trans_eq (by ring))

theorem J_low {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) : 1 ≤ J s t := by
  have i := J_int hs ht hd
  have h0 : (∫ _ : UnitParam, (1:ℝ) ∂law) = 1 := by simp
  rw [J_eq,← h0]
  apply integral_mono (integrable_const _) i
  intro θ
  have h1 := moment_lower 0 0 (hs.trans (arg_down ht θ))
    ((arg_up ht θ).trans_lt hd)
  norm_num at h1
  exact h1

end CQC.Cover.Edge
