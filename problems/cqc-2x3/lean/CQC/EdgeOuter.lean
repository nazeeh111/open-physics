import CQC.EdgeSize

/-! Six one-dimensional intervals for the part of the disk outside the high triangle. Only five univariate logarithms are required. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

open CQC.Cover.Numerics

theorem from_log {r x y : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hy : y ≤ A r) (he : r + r^3*(x+c/3) ≤ y) : x ≤ h (r^2)-c/3 := by
  have h1 := f_decomp (sq_nonneg r) (by nlinarith only [hr,hr'])
  rw [f,H,Real.sqrt_sq hr.le,if_neg hr.ne',div_eq_iff hr.ne'] at h1
  apply le_of_mul_le_mul_left _ (pow_pos hr 3)
  linarith only [hy,he,h1]

theorem threshold986 : 120/100 ≤ h (((986:ℝ)/1000)^2)-c/3 := by
  apply from_log (by norm_num) (by norm_num) (y := 247/100)
  · have a := log_bounds (x := ⟨986,1000,by decide⟩) (k := 7) (by decide) (by decide)
    have b : Fr.less ⟨247,100,by decide⟩ (low ⟨986,1000,by decide⟩ 7) = true := by decide +kernel
    have e := ((Fr.less_val b).trans_le a.1).le
    simpa only [Fr.val,Nat.cast_ofNat] using e
  norm_num [c]

theorem threshold975 : 100/100 ≤ h (((975:ℝ)/1000)^2)-c/3 := by
  apply from_log (by norm_num) (by norm_num) (y := 218/100)
  · have a := log_bounds (x := ⟨975,1000,by decide⟩) (k := 6) (by decide) (by decide)
    have b : Fr.less ⟨218,100,by decide⟩ (low ⟨975,1000,by decide⟩ 6) = true := by decide +kernel
    have e := ((Fr.less_val b).trans_le a.1).le
    simpa only [Fr.val,Nat.cast_ofNat] using e
  norm_num [c]

theorem threshold950 : 70/100 ≤ h (((950:ℝ)/1000)^2)-c/3 := by
  apply from_log (by norm_num) (by norm_num) (y := 183/100)
  · have a := log_bounds (x := ⟨950,1000,by decide⟩) (k := 5) (by decide) (by decide)
    have b : Fr.less ⟨183,100,by decide⟩ (low ⟨950,1000,by decide⟩ 5) = true := by decide +kernel
    have e := ((Fr.less_val b).trans_le a.1).le
    simpa only [Fr.val,Nat.cast_ofNat] using e
  norm_num [c]

theorem threshold880 : 40/100 ≤ h (((880:ℝ)/1000)^2)-c/3 := by
  apply from_log (by norm_num) (by norm_num) (y := 137/100)
  · have a := log_bounds (x := ⟨880,1000,by decide⟩) (k := 3) (by decide) (by decide)
    have b : Fr.less ⟨137,100,by decide⟩ (low ⟨880,1000,by decide⟩ 3) = true := by decide +kernel
    have e := ((Fr.less_val b).trans_le a.1).le
    simpa only [Fr.val,Nat.cast_ofNat] using e
  norm_num [c]

theorem threshold700 : 20/100 ≤ h (((700:ℝ)/1000)^2)-c/3 := by
  apply from_log (by norm_num) (by norm_num) (y := 86/100)
  · have a := log_bounds (x := ⟨700,1000,by decide⟩) (k := 2) (by decide) (by decide)
    have b : Fr.less ⟨86,100,by decide⟩ (low ⟨700,1000,by decide⟩ 2) = true := by decide +kernel
    have e := ((Fr.less_val b).trans_le a.1).le
    simpa only [Fr.val,Nat.cast_ofNat] using e
  norm_num [c]

theorem reciprocal_nonnegative {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) :
    0 ≤ reciprocal s t := by
  rcases hs.eq_or_lt with e|e
  · subst s; simp [reciprocal]
  exact (reciprocal_pos e (lt_of_lt_of_le (by norm_num) (full_pos e ht hd))).le

theorem reciprocal_le {s t k : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1)
    (hk : 0 < k) (h : k ≤ h s-c/3) : reciprocal s t ≤ 1/k := by
  rcases hs.eq_or_lt with e|e
  · subst s;rw [reciprocal,zero_div];positivity
  have p := h.trans (coef_lower e ht hd)
  rw [reciprocal,← coef_eq e,div_le_div_iff₀ (mul_pos e (hk.trans_le p)) hk,one_mul]
  exact mul_le_mul_of_nonneg_left p e.le

def band (j w : ℝ) := 26/100+110*j*w-38*w^2

theorem quadratic_band {k j w a b : ℝ} (ha : k ≤ band j a) (hb : k ≤ band j b)
    (hl : a ≤ w) (hu : w ≤ b) : k ≤ band j w := by
  rcases hl.eq_or_lt with e|e
  · rwa [← e]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (e.trans_le hu))
  unfold band at ha hb ⊢
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
      (sub_nonneg.mpr (e.le.trans hu))]

theorem band_test {a b u t k : ℝ} (ht : 0 ≤ t) (hd : u^2+t < 1)
    (hk : 0 < k) (hc : k ≤ h ((1-b)^2)-c/3) (hb : b ≤ 1)
    (h1 : 1/k ≤ band (54/100) a) (h2 : 1/k ≤ band (54/100) b)
    (hu : a ≤ 1-u) (hv : 1-u ≤ b) : reciprocal (u^2) t ≤ band (54/100) (1-u) := by
  have h3 : (1-b)^2 ≤ u^2 := pow_le_pow_left₀ (sub_nonneg.mpr hb) (by linarith) _
  have h4 := hc.trans (sub_le_sub_right (h_mono h3 (by linarith)) _)
  exact (reciprocal_le (sq_nonneg _) ht hd hk h4).trans (quadratic_band h1 h2 hu hv)

theorem first_bands {u t : ℝ} (ht : 0 ≤ t) (hd : u^2+t < 1)
    (hl : 1/100 ≤ 1-u) (hh : 1-u ≤ 3/10) :
    reciprocal (u^2) t ≤ band (54/100) (1-u) := by
  rcases le_or_gt (1-u) (14/1000) with h|h0
  · exact band_test (b := 14/1000) ht hd (by norm_num : (0:ℝ)<120/100)
      (by rw [show (1:ℝ)-14/1000 = 986/1000 by norm_num];exact threshold986) (by norm_num)
      (by norm_num [band]) (by norm_num [band]) hl h
  rcases le_or_gt (1-u) (25/1000) with h|h1
  · exact band_test (b := 25/1000) ht hd (by norm_num : (0:ℝ)<100/100)
      (by rw [show (1:ℝ)-25/1000 = 975/1000 by norm_num];exact threshold975) (by norm_num)
      (by norm_num [band]) (by norm_num [band]) h0.le h
  rcases le_or_gt (1-u) (50/1000) with h|h2
  · exact band_test (b := 50/1000) ht hd (by norm_num : (0:ℝ)<70/100)
      (by rw [show (1:ℝ)-50/1000 = 950/1000 by norm_num];exact threshold950) (by norm_num)
      (by norm_num [band]) (by norm_num [band]) h1.le h
  rcases le_or_gt (1-u) (120/1000) with h|h3
  · exact band_test (b := 120/1000) ht hd (by norm_num : (0:ℝ)<40/100)
      (by rw [show (1:ℝ)-120/1000 = 880/1000 by norm_num];exact threshold880) (by norm_num)
      (by norm_num [band]) (by norm_num [band]) h2.le h
  exact band_test (b := 300/1000) ht hd (by norm_num : (0:ℝ)<20/100)
      (by rw [show (1:ℝ)-300/1000 = 700/1000 by norm_num];exact threshold700) (by norm_num)
      (by norm_num [band]) (by norm_num [band]) h3.le (by linarith only [hh])

theorem last_band {u t : ℝ} (ht : 0 ≤ t) (hd : u^2+t < 1) (hl : 3/10 ≤ 1-u) :
    reciprocal (u^2) t ≤ band (8/10) (1-u) := by
  have hu : 1-u ≤ 2 := by nlinarith only [ht,hd]
  have hh : 1/3 ≤ h (u^2) := by
    have e := moment_lower 2 0 (sq_nonneg u) (by linarith)
    norm_num at e
    exact e
  exact (reciprocal_le (sq_nonneg _) ht hd (by norm_num : (0:ℝ)<7/100)
    (by unfold c;linarith only [hh])).trans
    (quadratic_band (by norm_num [band]) (by norm_num [band]) hl hu)

end CQC.Cover.Edge
