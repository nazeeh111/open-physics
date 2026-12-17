import CQC.RecoveryKernel

/-! The dimension-free factor 2 - √2 and the divided difference
for the measurement remainder. Includes vanishing likelihoods. -/

noncomputable section
namespace CQC.Entropy.Recovery

open Set Finset
open scoped ComplexConjugate

def gain : ℝ := 2 - Real.sqrt 2

def mean (a b : ℝ) : ℝ := if a = 0 ∨ b = 0 then 0 else slope (1/a) (1/b)

theorem mean_comm (a b : ℝ) : mean a b = mean b a := by
  unfold mean
  rw [slope_comm]
  simp only [or_comm]

private theorem log_upper {a b : ℝ} (ha : 0 < a) (h : a < b) :
    Real.log b - Real.log a ≤ (b-a)*(1/a+1/b)/2 := by
  let f := fun t : ℝ => ((t-a)*(1/a+1/t)/2) - (Real.log t - Real.log a)
  let g := fun t : ℝ => (1*(1/a+1/t)+(t-a)*(0+ -(1:ℝ)/t^2))/2 - (1/t-0)
  have hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t := by
    intro t ht
    have ht0 := (ha.trans_le ht.1).ne'
    have hi := hasDerivAt_id' t
    have hc := hasDerivAt_const t (1/a)
    have hu : HasDerivAt (fun u => 1/u) (-(1:ℝ)/t^2) t := by
      simpa only [one_div] using hi.inv ht0
    exact ((((hi.sub_const a).mul (hc.add hu)).div_const 2).sub
      ((hi.log ht0).sub (hasDerivAt_const t (Real.log a))))
  have hm : ∀ t ∈ Ioo a b, 0 < g t := by
    intro t ht
    have ht0 := ha.trans ht.1
    have e : g t = (t-a)^2/(2*a*t^2) := by
      unfold g
      field_simp
      ring
    rw [e]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.1.ne')) (by positivity)
  have H := incOn h hd hm
  unfold f at H
  linarith

private theorem bounds₁ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ a) :
    b ≤ mean a b ∧ mean a b ≤ (a+b)/2 := by
  rcases hb.eq_or_lt with e|e
  · subst b
    simp [mean]
    positivity
  have hpos := e.trans_le h
  rw [mean, if_neg (not_or.mpr ⟨hpos.ne',e.ne'⟩)]
  rcases h.eq_or_lt with e'|e'
  · subst a
    rw [slope_self, one_div_one_div]
    constructor <;> linarith
  have h1 := one_div_lt_one_div_of_lt e e'
  rw [slope_comm, slope, slopePath, if_neg h1.ne',show mix 1 (1/b) = 1/b by simp [mix],
    show mix 1 (1/a) = 1/a by simp [mix]]
  constructor
  · rw [le_div_iff₀ (sub_pos.mpr h1)]
    have hx := Real.log_le_sub_one_of_pos (div_pos e hpos)
    rw [Real.log_div e.ne' hpos.ne'] at hx
    simp only [one_div, Real.log_inv]
    rw [mul_sub, mul_inv_cancel₀ e.ne']
    linarith [show b*a⁻¹=b/a by ring]
  · rw [div_le_iff₀ (sub_pos.mpr h1)]
    have hx := log_upper (one_div_pos.mpr hpos) h1
    rw [one_div_one_div, one_div_one_div] at hx
    linarith

theorem mean_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ mean a b ∧ mean a b ≤ (a+b)/2 := by
  rcases le_total b a with h|h
  · rw [min_eq_right h]; exact bounds₁ ha hb h
  rw [min_eq_left h, mean_comm, add_comm]
  exact bounds₁ hb ha h

theorem gain_pos : 0 < gain := by
  unfold gain
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem gain_lt : gain < 1 := by
  unfold gain
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]

private theorem scale {a v : ℝ} (hv : 0 ≤ v) (h : a^2 ≤ 2*v^2) :
    gain * a/2 ≤ (1-gain)*v := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hh : Real.sqrt 2 * a / 2 ≤ v := by
    nlinarith only [hv,h,congrArg (fun t => t*a^2) h2]
  have hx := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr gain_lt.le)
  unfold gain at hx ⊢
  linarith only [hx,congrArg (fun t => t*a) h2]

theorem coefficient {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |mean a b - gain*((a+b)/2)| ≤ (1-gain)*Real.sqrt ((a^2+b^2)/2) := by
  let v := Real.sqrt ((a^2+b^2)/2)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have h2 : v^2 = (a^2+b^2)/2 := Real.sq_sqrt (by positivity)
  have h := mean_bounds ha hb
  rw [abs_le]
  constructor
  · rcases le_total b a with e|e
    · rw [min_eq_right e] at h
      linarith only [h.1, scale hv (show a^2 ≤ 2*v^2 by nlinarith [sq_nonneg b]),
        mul_le_mul_of_nonneg_right gain_lt.le hb, hb]
    rw [min_eq_left e] at h
    linarith only [h.1, scale hv (show b^2 ≤ 2*v^2 by nlinarith [sq_nonneg a]),
      mul_le_mul_of_nonneg_right gain_lt.le ha,ha]
  · have h3 : (a+b)/2 ≤ v := by nlinarith only [hv,h2,sq_nonneg (a-b)]
    linarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr gain_lt.le),h.2]

theorem pair_sq (z w : ℂ) (r : ℝ) :
    ‖z - (r:ℂ)*w‖^2 = ‖z‖^2+r^2*‖w‖^2-2*r*pair z w := by
  have eq (t : ℂ) : ‖t‖^2 = t.re^2 + t.im^2 := by
    linarith [Complex.sq_norm_sub_sq_re t]
  simp only [eq, pair, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem element {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z w : ℂ) :
    gain * ((‖z-(a:ℂ)*w‖^2 + ‖z-(b:ℂ)*w‖^2)/2) ≤
    ‖z‖^2 + (a^2+b^2)/2*‖w‖^2 - 2*mean a b * pair z w := by
  let v := Real.sqrt ((a^2+b^2)/2)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have h2 : v^2 = (a^2+b^2)/2 := Real.sq_sqrt (by positivity)
  let t := mean a b - gain*((a+b)/2)
  have h : |pair z w| ≤ ‖z‖*‖w‖ := by
    simpa [pair,norm_mul] using Complex.abs_re_le_norm (conj z*w)
  have hm : t * pair z w ≤ ((1-gain)*v) * (‖z‖*‖w‖) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul (coefficient ha hb) h (abs_nonneg _)
      (mul_nonneg (sub_nonneg.mpr gain_lt.le) hv)
  have hr := mul_nonneg (sub_nonneg.mpr gain_lt.le) (sq_nonneg (‖z‖-v*‖w‖))
  rw [pair_sq,pair_sq]
  unfold t at hm
  linarith only [hm,hr,congrArg (fun t => (1-gain)*t*‖w‖^2) h2]

end CQC.Entropy.Recovery
