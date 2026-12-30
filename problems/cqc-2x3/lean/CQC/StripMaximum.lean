import CQC.StripIntegral
import CQC.ExplicitBits

/-! The exact two candidate values for squared qubit bias s.
All information is in bits. Only Alice's two bases are required
to be mutually unbiased in the upper bound. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.Entropy CQC.Hidden CQC.Cover.Boundary
open CQC.Cover.Physical CQC.Cover.Physical.Bloch
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3200000

def binary (t : ℝ) : ℝ := 1 - energy t/(2*Real.log 2)

def ratio (s b : ℝ) : ℝ := incrementRatio b (1-s) (1-s)/(2*Real.log 2)

def best (s : ℝ) := max (ratio s (s/2)) (ratio s s)

theorem binary_eq (z : ℝ) : binary (z^2) = bits (law z) := by
  have hn := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [binary,bits,law_entropy]
  field_simp
  ring

theorem formula {s : ℝ} (hs : 0 < s) (hd : s ≤ 1) :
    best s = max (4*(binary (s/2)-binary (1-s/2))/(s*(2-s))) (binary s/s) := by
  have hn := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have he : energy 1 = 2*Real.log 2 := by norm_num [energy,MomentLift.g]
  have hm : 0 < 2-s := by linarith only [hd]
  have hj : 0 < 1-s/2 := by linarith only [hd]
  unfold best ratio incrementRatio binary
  rw [show s/2+(1-s)=1-s/2 by ring,show s+(1-s)=1 by ring,he]
  congr 1
  · field_simp
    ring
  field_simp
  ring_nf
  exact Or.inl trivial

theorem ratio_bound {s b : ℝ} (hs : 0 < s) (hd : s ≤ 1)
    (hl : s/2 ≤ b) (hr : b ≤ s) : ratio s b ≤ best s := by
  have m := increment_ends (show 0 < s/2 by positivity) (show s/2 < s by linarith)
    (sub_nonneg.mpr hd) (by linarith) hl hr
  have h := div_le_div_of_nonneg_right m
    (show 0 ≤ 2*Real.log 2 by positivity)
  unfold best ratio
  rcases le_total (incrementRatio (s/2) (1-s) (1-s))
    (incrementRatio s (1-s) (1-s)) with ho | ho
  · rw [max_eq_right ho] at h
    exact h.trans (le_max_right _ _)
  rw [max_eq_left ho] at h
  exact h.trans (le_max_left _ _)

theorem normalize {s a b i : ℝ} (he : a+b = s) (hb : 0 < b) (ha : a < 1)
    (h : 2*Real.log 2*i ≤ energy (1-a) - energy b) :
    i/(b*(1-a)) ≤ ratio s b := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h₀ := mul_pos hb (sub_pos.mpr ha)
  unfold ratio incrementRatio
  rw [show b+(1-s)=1-a by linarith only [he], one_div, inv_mul_eq_div]
  rw [div_le_div_iff₀ h₀ (by positivity)]
  rw [div_mul_cancel₀ _ h₀.ne',mul_comm]
  exact h

theorem measured_bound {Q R : Setting} {M : Mat AB}
    (hp : unbiased Q.first R.first) (hs : State M)
    (ho : mean (bornTable Q M)^2 ≤ mean (bornTable R M)^2)
    (hz : 0 < mean (bornTable R M)^2) :
    Support.measured (bornTable R M) /
      (mean (bornTable R M)^2 * (1-mean (bornTable Q M)^2)) ≤
      best (mean (bornTable Q M)^2 + mean (bornTable R M)^2) := by
  have hm := mean_bound hp hs
  rw [sum_means] at hm
  rw [Support.measured_eq (born_nonnegative R hs.1)]
  exact (normalize (a := mean (bornTable Q M)^2) rfl hz (by linarith only [hm,hz]) (capacity hp hs)).trans
    (ratio_bound (by positivity) hm (by linarith only [ho])
      (le_add_of_nonneg_left (sq_nonneg _)))

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.binary_eq
#print axioms CQC.Cover.Readout.formula
#print axioms CQC.Cover.Readout.ratio_bound
#print axioms CQC.Cover.Readout.normalize
#print axioms CQC.Cover.Readout.measured_bound
