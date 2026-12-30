import CQC.StripMaximum
import CQC.StripEstimate

/-! The worst normalized information among squared biases s at least
a prescribed threshold occurs at the threshold. Endpoint bounds use
only rational inequalities and a verified logarithm enclosure. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.Hidden CQC.MomentLift
set_option maxHeartbeats 3000000

theorem endpoint_le {a b c d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 1) (hm : a*d ≤ b*c) :
    (1/(b*c)) * (energy c-energy b) ≤ (1/(a*d)) * (energy d-energy a) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have he := hc.trans_le hcd
  exact mul_le_mul (one_div_le_one_div_of_le (mul_pos ha he) hm)
    (sub_le_sub (energy_mono hc.le hcd hd)
      (energy_mono ha.le hab ((hbc.trans hcd).trans hd)))
    (sub_nonneg.mpr (energy_mono hb.le hbc (hcd.trans hd)))
    (by positivity)

theorem decreasing {s t : ℝ} (hs : 0 < s) (ho : s ≤ t) (ht : t ≤ 1) :
    best t ≤ best s := by
  have hn : 0 ≤ 2*Real.log 2 := by positivity
  have h₁ : (s/2)*(1-s/2) ≤ (t/2)*(1-t/2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ho)
      (show 0 ≤ 2-s-t by linarith only [ho,ht])]
  unfold best ratio incrementRatio
  rw [show s/2+(1-s) = 1-s/2 by ring, show t/2+(1-t) = 1-t/2 by ring,
    show s+(1-s) = 1 by ring, show t+(1-t)=1 by ring]
  apply max_le_max
  · exact div_le_div_of_nonneg_right (endpoint_le (by positivity)
      (by linarith only [ho]) (by linarith only [ht]) (by linarith only [ho])
      (by linarith only [hs]) h₁) hn
  exact div_le_div_of_nonneg_right
    (endpoint_le hs ho ht le_rfl le_rfl (by simpa only [mul_one] using ho)) hn

theorem endpoint_cap {b : ℝ} (hl : 851/2000 ≤ b) (hr : b ≤ 851/1000) :
    ratio (851/1000) b ≤ 50/91 := by
  have hb : 0 < b := by linarith only [hl]
  let r := b+(1-851/1000)
  have hbr : b ≤ r := by unfold r; linarith
  have hv : r ≤ 1 := by unfold r; linarith only [hr]
  have e : r ≤ b+149/1000 := by unfold r; linarith
  have v := shorter_increment hl hbr hv e
  have hn := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm := mul_pos hb (hb.trans_le hbr)
  change 1/(b*r) * (energy r-energy b) / (2*Real.log 2) ≤ 50/91
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),div_le_iff₀ hm]
  linarith only [v]

theorem cutoff : 149/851 ≤ best (851/1000) ∧ best (851/1000) ≤ 50/91 := by
  constructor
  · have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
    have h₀ : energy 0 = 0 := by simp [energy,g]
    have h₁ : energy 1 = 2*Real.log 2 := by norm_num [energy,g]
    have h := below_line (a := 2*Real.log 2) (b := 0) energy_convex
      (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
      (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
      (by rw [h₀]; simp) (by rw [h₁]; simp)
      (show (0:ℝ) ≤ 851/1000 by norm_num) (by norm_num)
    unfold best
    refine le_trans ?_ (le_max_right _ _)
    unfold ratio incrementRatio
    rw [show (851/1000:ℝ)+(1-851/1000) = 1 by norm_num,h₁,le_div_iff₀ (by positivity)]
    linarith only [h]
  unfold best
  exact max_le (endpoint_cap (by norm_num) (by norm_num))
    (endpoint_cap (by norm_num) (by norm_num))

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.endpoint_le
#print axioms CQC.Cover.Readout.decreasing
#print axioms CQC.Cover.Readout.endpoint_cap
#print axioms CQC.Cover.Readout.cutoff
