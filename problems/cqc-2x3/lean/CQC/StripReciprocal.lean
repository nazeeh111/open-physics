import CQC.StripCapacity

/-! A supporting inequality for a product of three reciprocals.
It suffices to use the tangent bound for the logarithm four times. -/
noncomputable section
namespace CQC.Cover.Readout
set_option maxHeartbeats 2400000

theorem four_terms {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    4 ≤ a+b+c+1/(a*b*c) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < a*b*c by positivity)
  rw [Real.log_mul (by positivity) hc.ne',Real.log_mul ha.ne' hb.ne',← one_div] at h
  linarith only [h,Real.log_le_sub_one_of_pos ha,Real.log_le_sub_one_of_pos hb,
    Real.log_le_sub_one_of_pos hc]

theorem reciprocal_mix {a b c d e f p q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : p+q=1) :
    1 / ((p*a+q*d)*(p*b+q*e)*(p*c+q*f)) ≤
      p * (1 / (a*b*c)) + q * (1 / (d*e*f)) := by
  have blend {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < p*u+q*v := by
    rcases hp.eq_or_lt with k|k
    · rw [← k,zero_mul,zero_add]
      exact mul_pos (by linarith only [hm,k]) hv
    exact add_pos_of_pos_of_nonneg (mul_pos k hu) (mul_nonneg hq hv.le)
  let x := p*a+q*d
  let y := p*b+q*e
  let z := p*c+q*f
  have hx : 0 < x := blend ha hd
  have hy : 0 < y := blend hb he
  have hz : 0 < z := blend hc hf
  have l := four_terms (div_pos ha hx) (div_pos hb hy) (div_pos hc hz)
  have r := four_terms (div_pos hd hx) (div_pos he hy) (div_pos hf hz)
  rw [div_mul_div_comm,div_mul_div_comm,one_div,inv_div] at l
  rw [div_mul_div_comm,div_mul_div_comm,one_div,inv_div] at r
  have tx : p*(a/x)+q*(d/x) = 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_self hx.ne'
  have ty : p*(b/y)+q*(e/y) = 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_self hy.ne'
  have tz : p*(c/z)+q*(f/z) = 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_self hz.ne'
  have h : 1 ≤ p*(x*y*z/(a*b*c))+q*(x*y*z/(d*e*f)) := by
    linarith only [mul_le_mul_of_nonneg_left l hp,mul_le_mul_of_nonneg_left r hq,
      tx,ty,tz,hm]
  apply le_of_mul_le_mul_left _ (show 0 < x*y*z by positivity)
  change x*y*z * (1/(x*y*z)) ≤ _
  rw [mul_one_div,div_self (by positivity),mul_add,
    mul_left_comm _ p,mul_left_comm _ q,mul_one_div,mul_one_div]
  exact h

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.four_terms
#print axioms CQC.Cover.Readout.reciprocal_mix
