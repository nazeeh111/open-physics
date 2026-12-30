import CQC.StripEstimate
import CQC.StripWeights

/-! The one-order supporting-plane estimate retains the full
coefficient. The table with larger squared mean controls the product. -/
noncomputable section
namespace CQC.Cover.Rigidity
open CQC.Entropy CQC.Cover.Boundary CQC.Cover.Physical
open CQC.Cover.Physical.Bloch
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3000000
variable {Q R : Setting} {M : Mat AB}

theorem scaled_order (hp : unbiased Q.first R.first) (hs : State M)
    (hd : 851/1000 ≤ mean (bornTable Q M)^2 + mean (bornTable R M)^2)
    (ho : mean (bornTable Q M)^2 ≤ mean (bornTable R M)^2) :
    91/50 * Real.log 2 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      mean (bornTable R M)^2 * variance (bornTable Q M) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h := Readout.scaled_capacity hp hs hd ho
  have hq : Real.log 2 * mutualBits (bornTable Q M) = information (bornTable Q M) := by
    rw [mutualBits,mul_div_cancel₀ _ h2.ne']
  have e := mul_le_mul_of_nonneg_left (closed_variance Q hs)
    (sq_nonneg (mean (bornTable R M)))
  rw [← hq] at e
  have k := mul_le_mul_of_nonneg_left h (mul_nonneg h2.le (measured_bits Q hs).1)
  linarith only [k,e]

private theorem paid (hp : unbiased Q.first R.first) (hs : State M)
    (hd : 851/1000 ≤ mean (bornTable Q M)^2 + mean (bornTable R M)^2)
    (ho : mean (bornTable Q M)^2 ≤ mean (bornTable R M)^2)
    (ha : Plane.Supports (mean (bornTable Q M)) (mean (bornTable R M))) :
    91/2500000000000000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M := by
  apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [scaled_order hp hs hd ho,one_order hp hs ha]

theorem high_product (hp : unbiased Q.first R.first) (hs : State M)
    (ha : Plane.Above (smallMean Q R M) (largeMean Q R M))
    (hr : 851/1000 ≤ smallMean Q R M ^ 2 + largeMean Q R M ^ 2) :
    91/2500000000000000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rcases (mean_bound hp hs).eq_or_lt with he|he
  · have a := (pure_circle hp hs he).2
    rw [sum_means] at he
    rw [a,(pure_readout hp hs he).1,zero_mul,mul_zero]
    exact (subadditivity hs).1
  have h : Plane.Supports (mean (bornTable Q M)) (mean (bornTable R M)) :=
    Plane.Supports.unsort (Plane.supports_above ha he)
  rw [sum_means] at hr
  rcases le_total (mean (bornTable Q M)^2) (mean (bornTable R M)^2) with ho|ho
  · exact paid hp hs hr ho h
  rw [add_comm] at hr
  have g : defect R Q M = defect Q R M := by rw [defect,defect,add_comm]
  rw [← g, mul_comm (mutualBits (bornTable Q M))]
  exact paid (unbiased_reverse hp) hs hr ho h.swap

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.scaled_order
#print axioms CQC.Cover.Rigidity.high_product
