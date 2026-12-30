import CQC.StripThreshold
import CQC.StripSharper

/-! Keep the exact normalized readout coefficient in the supporting
region. Only Alice's axes are constrained. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.Entropy CQC.Cover.Boundary CQC.Cover.Physical
open CQC.Cover.Physical.Bloch CQC.Cover.Rigidity
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3200000

def factor : ℝ := (2/100000000000000) / best (851/1000)

theorem best_pos : 0 < best (851/1000) :=
  (by norm_num : (0:ℝ)<149/851).trans_le cutoff.1

theorem bracket : 91/2500000000000000 ≤ factor ∧ factor ≤ 1/10000000000 := by
  rw [factor,le_div_iff₀ best_pos,div_le_iff₀ best_pos]
  constructor
  · linarith only [cutoff.2]
  linarith only [cutoff.1]

variable {Q R : Setting} {M : Mat AB}

theorem ordered_cap (hp : unbiased Q.first R.first) (hs : State M)
    (hd : 851/1000 ≤ mean (bornTable Q M)^2 + mean (bornTable R M)^2)
    (ho : mean (bornTable Q M)^2 ≤ mean (bornTable R M)^2) :
    mutualBits (bornTable R M) ≤
      best (851/1000) * (mean (bornTable R M)^2 * (1-mean (bornTable Q M)^2)) := by
  have hb : 0 < mean (bornTable R M)^2 := by linarith only [hd,ho]
  have u := mean_bound hp hs
  rw [sum_means] at u
  have hv : 0 < 1 - mean (bornTable Q M)^2 := by linarith only [u,hb]
  have k := (measured_bound hp hs ho hb).trans (decreasing (by norm_num) hd u)
  rw [Support.measured_eq (born_nonnegative R hs.1),div_le_iff₀ (mul_pos hb hv)] at k
  exact k

theorem pay_order (hp : unbiased Q.first R.first) (hs : State M)
    (hd : 851/1000 ≤ mean (bornTable Q M)^2 + mean (bornTable R M)^2)
    (ho : mean (bornTable Q M)^2 ≤ mean (bornTable R M)^2)
    (ha : Plane.Supports (mean (bornTable Q M)) (mean (bornTable R M))) :
    factor * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤ defect Q R M := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hq : Real.log 2 * mutualBits (bornTable Q M) = information (bornTable Q M) := by
    rw [mutualBits,mul_div_cancel₀ _ h₂.ne']
  have t := ordered_cap hp hs hd ho
  have e := mul_le_mul_of_nonneg_left (closed_variance Q hs)
    (sq_nonneg (mean (bornTable R M)))
  rw [← hq] at e
  have k := mul_le_mul_of_nonneg_left t (mul_nonneg h₂.le (measured_bits Q hs).1)
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ best_pos]
  apply le_of_mul_le_mul_left _ h₂
  linarith only [k,mul_le_mul_of_nonneg_left e best_pos.le,
    mul_le_mul_of_nonneg_left (one_order hp hs ha) best_pos.le]

theorem exact_plane (hp : unbiased Q.first R.first) (hs : State M)
    (ha : Plane.Above (smallMean Q R M) (largeMean Q R M))
    (hr : 851/1000 ≤ smallMean Q R M ^ 2 + largeMean Q R M ^ 2) :
    factor * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤ defect Q R M := by
  rcases (mean_bound hp hs).eq_or_lt with he|he
  · have a := (pure_circle hp hs he).2
    rw [sum_means] at he
    rw [a,(pure_readout hp hs he).1,zero_mul,mul_zero]
    exact (subadditivity hs).1
  have h : Plane.Supports (mean (bornTable Q M)) (mean (bornTable R M)) :=
    Plane.Supports.unsort (Plane.supports_above ha he)
  rw [sum_means] at hr
  rcases le_total (mean (bornTable Q M)^2) (mean (bornTable R M)^2) with ho|ho
  · exact pay_order hp hs hr ho h
  rw [add_comm] at hr
  have g : defect R Q M = defect Q R M := by rw [defect,defect,add_comm]
  rw [← g, mul_comm (mutualBits (bornTable Q M))]
  exact pay_order (unbiased_reverse hp) hs hr ho h.swap

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.best_pos
#print axioms CQC.Cover.Readout.bracket
#print axioms CQC.Cover.Readout.ordered_cap
#print axioms CQC.Cover.Readout.pay_order
#print axioms CQC.Cover.Readout.exact_plane
