import CQC.EdgeEndpoint
import CQC.EdgeSize

/-! Uniform and rescaled upper bounds near the vertical edge. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

theorem scaled_log {d b U : ℝ} (hd : 0 < d) (hb : d ≤ b) (hu : 1 ≤ U)
    (he : Real.log (4/b) ≤ U) : d*Real.log (4/d) ≤ b*U := by
  have hb' := hd.trans_le hb
  have f : Real.log (4/d) = Real.log (4/b) + Real.log (b/d) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < b/d)
  have l := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_sub,mul_div_cancel₀ _ hd.ne',mul_one] at l
  rw [f]
  linarith only [l,mul_le_mul_of_nonneg_left he hd.le,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb)]

theorem sqrt_log {d b U : ℝ} (hd : 0 < d) (hb : d ≤ b)
    (he : Real.log (4/b) ≤ U) :
    Real.sqrt d*Real.log (4/d) ≤ Real.sqrt d*U + 2*(Real.sqrt b-Real.sqrt d) := by
  have hb' := hd.trans_le hb
  have a := Real.sqrt_pos.mpr hd
  have v := Real.sqrt_pos.mpr hb'
  have f : Real.log (4/d) = Real.log (4/b) + 2*Real.log (Real.sqrt b/Real.sqrt d) := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,← Real.log_pow,div_pow,Real.sq_sqrt hb'.le,
      Real.sq_sqrt hd.le,← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h := Real.log_le_sub_one_of_pos (div_pos v a)
  have l := mul_le_mul_of_nonneg_left h a.le
  rw [mul_sub,mul_div_cancel₀ _ a.ne',mul_one] at l
  rw [f]
  linarith only [l,mul_le_mul_of_nonneg_left he a.le]

theorem raw_price {m s t : ℝ} (hm : 0 < m) (hs : m ≤ s) (ht : 0 ≤ t)
    (hd : s+t < 1) :
    2*m^2*(coef s t + c*h t)+2*m ≤ Real.log (4/(1-s)) + t/(1-s) := by
  have hs0 := hm.trans_le hs
  have hx := full_pos hs0 ht hd
  have ht' : t < 1 := by linarith
  have hh : 0 ≤ h t := integral_nonneg (value_nonneg 2 0 ht')
  have hc : 0 ≤ coef s t+c*h t := add_nonneg (by linarith) (mul_nonneg (by norm_num [c]) hh)
  have h0 := J_low (s := 0) le_rfl ht (by simpa using ht')
  have h1 := mul_le_mul_of_nonneg_right hs hc
  have h2 := coef_eq hs0 t
  rw [base] at h2
  have h3 : m*(coef s t+c*h t)+1 ≤ J s t := by linarith only [h2,h1,h0]
  have he := (le_div_iff₀ (by positivity : 0 < 2*m)).mp (h3.trans (J_upper hm hs ht hd))
  linarith only [he]

theorem price_bound {s t m b U : ℝ} (hm : 0 < m) (hs : m ≤ s) (ht : 0 ≤ t)
    (hd : s+t < 1) (hb : 1-s ≤ b) (hu : 1 ≤ U) (he : Real.log (4/b) ≤ U) :
    2*m^2*((1-s)*(coef s t+c*h t)) ≤ b*(U+1) := by
  have d : 0 < 1-s := by linarith
  have q := mul_le_mul_of_nonneg_left (raw_price hm hs ht hd) d.le
  rw [mul_add (1-s) (Real.log _),mul_div_cancel₀ _ d.ne'] at q
  linarith only [q,hd,hb,scaled_log d hb hu he,mul_pos d hm]

theorem edge_price {s t : ℝ} (hs : 49/50 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) :
    (1-s)*(coef s t+c*h t) ≤ 33/500 := by
  have he := price_bound (by norm_num) hs ht hd (show 1-s ≤ 1/50 by linarith)
    (show (1:ℝ) ≤ 530/100 by norm_num) (by convert ln200.le using 2; norm_num)
  linarith only [he]

theorem cap_price {s t : ℝ} (hs : 999/1000 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) :
    (1-s)*(coef s t+c*h t) ≤ 1/200 := by
  have he := price_bound (by norm_num) hs ht hd (show 1-s ≤ 1/1000 by linarith)
    (show (1:ℝ) ≤ 830/100 by norm_num) (by convert ln4000.le using 2; norm_num)
  linarith only [he]

end CQC.Cover.Edge
