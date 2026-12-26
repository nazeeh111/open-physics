import CQC.HiddenSupport
import CQC.CoverNumerics

/-! Five rational logarithm enclosures for the reciprocal estimate. The underlying power series is checked in CoverNumerics. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

open CQC.Cover.Numerics CQC.Cover.Log

theorem log_ratio {x : Fr} (hx : x.n < x.d) :
    Real.log ((1+x.val)/(1-x.val)) = 2*atanh x.val := by
  rw [Real.log_div (by linarith only [x.nonnegative] : 1+x.val ≠ 0)
    (sub_pos.mpr (Fr.under hx)).ne',atanh]
  ring

theorem log_lower {x y : Fr} {k : ℕ} (hx : x.n < x.d)
    (hk : shift x k ≤ x.d+x.n) (hl : y.less (low x k) = true) :
    2*y.val < Real.log ((1+x.val)/(1-x.val)) := by
  rw [log_ratio hx]
  exact mul_lt_mul_of_pos_left ((Fr.less_val hl).trans_le (log_bounds hx hk).1) (by norm_num)

theorem log_upper {x y : Fr} {k : ℕ} (hx : x.n < x.d)
    (hk : shift x k ≤ x.d+x.n) (hl : (high x k hx).less y = true) :
    Real.log ((1+x.val)/(1-x.val)) < 2*y.val := by
  rw [log_ratio hx]
  exact mul_lt_mul_of_pos_left ((log_bounds hx hk).2.trans_lt (Fr.less_val hl)) (by norm_num)

theorem ln197 : 528/100 < Real.log 197 := by
  have h := log_lower (x := ⟨196,198,by decide⟩) (k := 7) (y := ⟨264,100,by decide⟩)
    (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at h ⊢
  exact h

theorem ln3990 : 828/100 < Real.log 3990 := by
  have h := log_lower (x := ⟨3989,3991,by decide⟩) (k := 11) (y := ⟨414,100,by decide⟩)
    (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at h ⊢
  exact h

theorem ln200 : Real.log 200 < 530/100 := by
  have h := log_upper (x := ⟨199,201,by decide⟩) (k := 7) (y := ⟨265,100,by decide⟩)
    (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at h ⊢
  exact h

theorem ln4000 : Real.log 4000 < 830/100 := by
  have h := log_upper (x := ⟨3999,4001,by decide⟩) (k := 11) (y := ⟨415,100,by decide⟩)
    (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at h ⊢
  exact h

theorem ln8000 : Real.log 8000 < 1798/200 := by
  have h := log_upper (x := ⟨7999,8001,by decide⟩) (k := 12) (y := ⟨899,200,by decide⟩)
    (by decide) (by decide) (by decide +kernel)
  norm_num [Fr.val] at h ⊢
  exact h

theorem f_log {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    2*Real.sqrt s * f s = Real.log ((1+Real.sqrt s)/(1-Real.sqrt s)) := by
  have hu := Real.sqrt_pos.mpr hs
  have hv : Real.sqrt s < 1 := by nlinarith only [Real.sq_sqrt hs.le,ht]
  rw [f,H,if_neg hu.ne',A,Real.log_div (by positivity) (sub_pos.mpr hv).ne']
  field_simp

theorem f98 : 266/100 < f (49/50) := by
  have e : Real.sqrt (49/50) < 99/100 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 49/50)]
  have j : 98/99 < Real.sqrt (49/50) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h : (197:ℝ) < (1+Real.sqrt (49/50))/(1-Real.sqrt (49/50)) := by
    rw [lt_div_iff₀ (by linarith only [e])]
    linarith only [j]
  have m := ln197.trans (Real.log_lt_log (by norm_num) h)
  rw [← f_log (by norm_num) (by norm_num)] at m
  by_contra! g
  linarith only [m,e,mul_le_mul_of_nonneg_left g (Real.sqrt_nonneg (49/50))]

theorem f999 : 414/100 < f (999/1000) := by
  have e : Real.sqrt (999/1000) < 1 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 999/1000)]
  have j : 3989/3991 < Real.sqrt (999/1000) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h : (3990:ℝ) < (1+Real.sqrt (999/1000))/(1-Real.sqrt (999/1000)) := by
    rw [lt_div_iff₀ (by linarith only [e])]
    linarith only [j]
  have m := ln3990.trans (Real.log_lt_log (by norm_num) h)
  rw [← f_log (by norm_num) (by norm_num)] at m
  by_contra! g
  linarith only [m,e,mul_le_mul_of_nonneg_left g (Real.sqrt_nonneg (999/1000))]

end CQC.Cover.Edge
