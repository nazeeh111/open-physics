import CQC.RigidProduct

/-! Convert the variance estimate to classical information in bits.
The lower bound on log 2 uses four positive rational factors. -/
noncomputable section
namespace CQC.Cover.Columns
open CQC.Cover.Physical CQC.Cover.Boundary CQC.Entropy
open CQC.Cover.Rigidity
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2000000

theorem log_lower : 63/100 ≤ Real.log 2 := by
  have a := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<6/5)
  have b := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<125/108)
  have e : Real.log 2 = 3*Real.log (6/5)+Real.log (125/108) := by
    rw [show (2:ℝ)=(6/5)^3*(125/108) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  norm_num at a b
  linarith only [a,b,e]

variable {Q R : Setting} {M : Mat AB}

theorem information_bound (hs : State M) (hx : |mean (bornTable Q M)| ≤ 1/5) :
    Real.log 2 * mutualBits (bornTable Q M) ≤ 25/24 * variance (bornTable Q M) := by
  have e := Rigidity.square_le hx
  have h := Relative.weighted_table (born_nonnegative Q hs.1)
    (by rw [born_total,hs.2,Complex.one_re]) (by linarith only [e])
    (by norm_num : (0:ℝ) ≤ 1) (c := 25/24) (by linarith only [e])
  rw [one_mul] at h
  rw [mutualBits,mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  exact h

theorem measured_pair (hs : State M) (h : largeMean Q R M ≤ 1/5) :
    (Real.log 2)^2 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      (25/24)^2 * (variance (bornTable Q M)*variance (bornTable R M)) := by
  obtain ⟨hx,hz⟩ := max_le_iff.mp h
  have vQ := variance_nonnegative (born_nonnegative Q hs.1)
    (by rw [born_total,hs.2,Complex.one_re])
  have e := mul_le_mul (information_bound hs hx) (information_bound hs hz)
    (mul_nonneg (Real.log_pos (by norm_num : (1:ℝ)<2)).le (measured_bits R hs).1)
    (mul_nonneg (by norm_num) vQ)
  linarith only [e]

theorem convert_pair (s : State M) (hm : largeMean Q R M ≤ 1/5)
    (ha : variance (bornTable Q M)*variance (bornTable R M) ≤
      1200^2*(Real.log 2*defect Q R M+reserve Q R M))
    (hc : 1/4000*reserve Q R M ≤ Real.log 2*defect Q R M) :
    1/10000000000 * (mutualBits (bornTable Q M)*mutualBits (bornTable R M)) ≤
      defect Q R M := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have g := mul_nonneg (measured_bits Q s).1 (measured_bits R s).1
  have p := mul_nonneg h2.le g
  apply le_of_mul_le_mul_left _ h2
  linarith only [measured_pair s hm,ha,hc,reserve_nonnegative Q R s,
    mul_le_mul_of_nonneg_right log_lower p]

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.log_lower
#print axioms CQC.Cover.Columns.information_bound
#print axioms CQC.Cover.Columns.measured_pair
#print axioms CQC.Cover.Columns.convert_pair
