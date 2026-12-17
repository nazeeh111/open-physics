import CQC.Radial

/-! A comparison bound for the radial slope without a Taylor expansion at zero. -/

noncomputable section
open Set Filter Topology
namespace CQC

def slopeRatio (t l : ℝ) : ℝ :=
  l * ((1+t)*l - 3+t) / (t*(1-t)*(l-1))

theorem slope_increasing {t a b : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : 1 < a) (hab : a ≤ b) : slopeRatio t a ≤ slopeRatio t b := by
  have hb := ha.trans_le hab
  have ht0 : 0 < t*(1-t) := mul_pos ht (by linarith)
  rw [slopeRatio, slopeRatio, div_le_div_iff₀
    (mul_pos ht0 (sub_pos.mpr ha)) (mul_pos ht0 (sub_pos.mpr hb))]
  have h := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ (1+t)*(a-1)*(b-1) + 2*(1-t) by
      have h1 := sub_pos.mpr ha
      have h2 := sub_pos.mpr hb
      have h3 := sub_pos.mpr ht'
      positivity)
  linarith only [mul_nonneg ht0.le h]

theorem barrier_ratio {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    11/5 < slopeRatio t (3-11/5*t) ∧ slopeRatio t (3-11/5*t) < 3 := by
  have hp : 0 < t*(1-t)*(3-11/5*t-1) :=
    mul_pos (mul_pos ht (by linarith)) (by linarith)
  rw [slopeRatio, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · linarith only [mul_pos ht (show 0 < 25-33*t by linarith)]
  · have hq : 0 < 15-51*t+44*t^2 := by nlinarith [sq_nonneg (88*t-51)]
    linarith only [mul_pos ht hq]

theorem hasDeriv_L {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasDerivAt L (-(slopeRatio (k r) (L r)) * dk r) r := by
  have hk := k_pos hr hr1
  have hk' := k_lt_sq hr hr1
  have h1 : 0 < 1-k r := by nlinarith
  have h2 : 0 < r^2 - k r := sub_pos.mpr hk'
  have h3 : 0 < 1-r^2 := by nlinarith
  convert ((hasDerivAt_id' r).pow 2).div (hasDeriv_k hr hr1) hk.ne' using 1
  simp only [slopeRatio, dk, L]
  norm_num
  field_simp
  ring

theorem left_slope {f : ℝ → ℝ} {d a b t : ℝ} (h : IsMaxOn f (Icc a b) t)
    (ha : a < t) (hb : t ≤ b) (hd : HasDerivAt f d t) : 0 ≤ d := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (show a-t < 0 by linarith)] with w hw
  have h1 : f (t+w) ≤ f t := h (show t+w ∈ Icc a b from
    ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hw.2.le) (sub_nonpos.mpr h1)

theorem k_mono {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr1 : r < 1) :
    k s ≤ k r := by
  rcases hsr.eq_or_lt with he | ht
  · rw [he]
  · exact (k_strict hs ht hr1).le

theorem barrier {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hkr : k r ≤ 1/2) :
    L r ≤ 3-11/5*k r := by
  let f : ℝ → ℝ := fun t => L t + 11/5*k t
  by_contra! h
  have hh : 3 < f r := by dsimp [f]; linarith
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr
    (show 0 < (f r-3)/4 from div_pos (sub_pos.mpr hh) (by norm_num)))
  obtain ⟨hbr,hbsmall⟩ := lt_min_iff.mp hb'
  have hb1 := hbr.trans hr1
  have hsmall : f b < f r := by
    have h1 := (radial_bounds hb hb1).2
    have h2 := k_lt_sq hb hb1
    change L b + 11/5*k b < f r
    nlinarith
  have hd (t : ℝ) (ht : t ∈ Icc b r) :
      HasDerivAt f (-slopeRatio (k t) (L t) * dk t + 11/5*dk t) t := by
    have h1 := hb.trans_le ht.1
    have h2 := ht.2.trans_lt hr1
    exact (hasDeriv_L h1 h2).add ((hasDeriv_k h1 h2).const_mul _)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hbr.le)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  have htop : f r ≤ f t := hm (right_mem_Icc.mpr hbr.le)
  have hbt : b < t := lt_of_le_of_ne ht.1 (by
    intro he
    rw [← he] at htop
    exact (not_le_of_gt hsmall) htop)
  have hp := left_slope hm hbt ht.2 (hd t ht)
  have ht0 := hb.trans hbt
  have ht1 := ht.2.trans_lt hr1
  have hkt := k_pos ht0 ht1
  have hkt' := (k_mono ht0 ht.2 hr1).trans hkr
  have hL : 3-11/5*k t ≤ L t := by
    have hh' := hh.trans_le htop
    dsimp [f] at hh'
    linarith
  have hrati := (barrier_ratio hkt hkt').1.trans_le
    (slope_increasing hkt (by linarith) (by linarith) hL)
  linarith only [hp, mul_lt_mul_of_pos_right hrati (dk_pos ht0 ht1)]

theorem radial_slope {s r : ℝ} (hs : 0 < s) (hsr : s < r) (hr1 : r < 1)
    (hkr : k r ≤ 1/2) : L s + 3*k s < L r + 3*k r := by
  refine incOn (f := fun t => L t + 3*k t)
    (d := fun t => -slopeRatio (k t) (L t)*dk t + 3*dk t) hsr ?_ ?_
  · intro t ht
    have ht0 := hs.trans_le ht.1
    have ht1 := ht.2.trans_lt hr1
    exact (hasDeriv_L ht0 ht1).add ((hasDeriv_k ht0 ht1).const_mul _)
  · intro t ht
    have ht0 := hs.trans ht.1
    have ht1 := ht.2.trans hr1
    have hkt := k_pos ht0 ht1
    have hkt' := (k_mono ht0 ht.2.le hr1).trans hkr
    have hL : 1 < L t := by
      nlinarith [(radial_bounds ht0 ht1).1]
    have hrati := (slope_increasing hkt (by linarith) hL (barrier ht0 ht1 hkt')).trans_lt
      (barrier_ratio hkt hkt').2
    exact (by rw [neg_mul, neg_add_eq_sub]; exact sub_pos.mpr (mul_lt_mul_of_pos_right hrati (dk_pos ht0 ht1)) : 0 < -slopeRatio (k t) (L t) * dk t + 3 * dk t)

theorem slope_from_zero {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hkr : k r ≤ 1/2) :
    3 ≤ L r + 3*k r := by
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr
    (show 0 < (3-(L r+3*k r))/2 by linarith))
  obtain ⟨hsr,hsmall⟩ := lt_min_iff.mp hs'
  have hs1 := hsr.trans hr1
  nlinarith [(radial_bounds hs hs1).1, k_pos hs hs1, radial_slope hs hsr hr1 hkr]

end CQC
