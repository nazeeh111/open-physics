import CQC.EdgePrice
import CQC.EdgeVariation

/-! Slope comparisons with square-root scaling. No logarithmic bound is evaluated at the singular endpoint. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

def Near (s t : ℝ) := 999/1000 ≤ s ∧ 0 ≤ t ∧ s+t < 1
def fraction (s t : ℝ) := t/(1-s)

variable {s t : ℝ}

theorem Near.high (p : Near s t) : High s t :=
  ⟨by linarith only [p.1],p.2⟩

theorem Near.width (p : Near s t) : 1-s ≤ 1/1000 := by linarith only [p.1]

theorem Near.frac (p : Near s t) : 0 ≤ fraction s t ∧ fraction s t ≤ 1 := by
  have d := sub_pos.mpr p.high.lt
  exact ⟨div_nonneg p.2.1 d.le,(div_le_one d).mpr (by linarith only [p.2.2])⟩

theorem log_price (p : Near s t) :
    coef s t ≤ 502/1000*(Real.log (4/(1-s))+fraction s t) - 126/100 := by
  have h := raw_price (by norm_num) p.1 p.2.1 p.2.2
  have ll := (h_small p.2.1 p.high.small).1
  unfold c at h
  unfold fraction
  linarith only [h,ll,p.high.pos_coef]

theorem low_width (p : Near s t) (hd : 1/2000 ≤ 1-s) :
    26/100 ≤ reciprocal s t := by
  have u : 4/(1-s) ≤ 8000 := by
    rw [div_le_iff₀ (sub_pos.mpr p.high.lt)]
    linarith
  have hp := div_pos (by norm_num : (0:ℝ)<4) (sub_pos.mpr p.high.lt)
  have hl := (Real.log_le_log hp u).trans ln8000.le
  have he : coef s t ≤ 19/5 := by linarith only [hl,log_price p,p.frac.2]
  rw [reciprocal,le_div_iff₀ p.high.pos_base,← coef_eq p.high.pos]
  linarith only [mul_le_mul_of_nonneg_left he p.high.pos.le,p.high.pos]

theorem square_price (p : Near s t) {b U A : ℝ} (hd : 1-s ≤ b)
    (hu : 8 ≤ U) (hl : Real.log (4/b) ≤ U) (ha : 502/1000*U-126/100 ≤ A) :
    (1-s)*coef s t^2 ≤ b*(A+502/1000*fraction s t)^2 := by
  have d := sub_pos.mpr p.high.lt
  have b0 := d.trans_le hd
  let u := Real.sqrt (1-s)
  let v := Real.sqrt b
  have e : u ≤ v := Real.sqrt_le_sqrt hd
  have e0 : 0 < u := Real.sqrt_pos.mpr d
  have v0 := e0.trans_le e
  have t1 := mul_le_mul_of_nonneg_left (log_price p) e0.le
  have t2 : u*Real.log (4/(1-s)) ≤ u*U+2*(v-u) := sqrt_log d hd hl
  have t3 : u*coef s t ≤ v*(A+502/1000*fraction s t) := by
    linarith only [t1,t2,mul_le_mul_of_nonneg_right e p.frac.1,
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr e),mul_le_mul_of_nonneg_left ha v0.le,e]
  have sq := pow_le_pow_left₀ (mul_nonneg e0.le p.high.pos_coef.le) t3 2
  rw [mul_pow,mul_pow,show u^2 = 1-s from Real.sq_sqrt d.le,
    show v^2 = b from Real.sq_sqrt b0.le] at sq
  exact sq

def lowerSlope (s t : ℝ) := 49/100+245/1000*fraction s t

theorem price55 (p : Near s t) : 55*((1-s)*coef s t^2) ≤ lowerSlope s t := by
  have h := square_price p p.width (show (8:ℝ) ≤ 830/100 by norm_num)
    (by convert ln4000.le using 2; norm_num) (show (502:ℝ)/1000*(830/100)-126/100 ≤ 292/100 by norm_num)
  unfold lowerSlope
  linarith only [h,p.frac.1,p.frac.2,mul_nonneg p.frac.1 (sub_nonneg.mpr p.frac.2)]

theorem price90 (p : Near s t) (d : 1-s ≤ 1/2000) :
    90*((1-s)*coef s t^2) ≤ lowerSlope s t := by
  have h := square_price p d (show (8:ℝ) ≤ 1798/200 by norm_num)
    (by convert ln8000.le using 2; norm_num) (show (502:ℝ)/1000*(1798/200)-126/100 ≤ 327/100 by norm_num)
  unfold lowerSlope
  linarith only [h,p.frac.1,p.frac.2,mul_nonneg p.frac.1 (sub_nonneg.mpr p.frac.2)]

end CQC.Cover.Edge
