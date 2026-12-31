import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Endpoint estimates for the complex family

Two tangents to the exponential give the left decay bound. This works
at real zeros as well and needs no logarithm of a root distance.
-/

noncomputable section
namespace Ordinary

open Real

def B (s : ℝ) : ℝ := s ^ (1 / (s - 1))

def radius (s : ℝ) : ℝ := 1 / (8*s)

def weight (z : ℂ) : ℝ := ‖(-1 : ℂ) - z‖ / ‖1 - z‖

def factor (x : ℝ) (z : ℂ) : ℝ := ‖(x : ℂ) - z‖ / ‖1 - z‖

def Marker (s : ℝ) (z : ℂ) : Prop := ‖(-1 : ℂ) - z‖ ≤ radius s

def Regular (s : ℝ) (z : ℂ) : Prop :=
  0 ≤ z.re ∧ z.re ≤ 1/2 ∧ |z.im| ≤ 1 ∧ weight z ≤ B s

theorem B_pos {s : ℝ} (h : 6 ≤ s) : 0 < B s :=
  Real.rpow_pos_of_pos (by linarith) _

theorem log_B {s : ℝ} (h : 6 ≤ s) : Real.log (B s) = Real.log s / (s - 1) := by
  rw [B, Real.log_rpow (by linarith : 0 < s)]
  ring

theorem B_le {s : ℝ} (h : 6 ≤ s) : B s ≤ 3/2 := by
  have h6 : Real.log 6 ≤ 5 * Real.log (3/2) := by
    have c := Real.log_le_log (by norm_num : (0:ℝ) < 6)
      (by norm_num : (6:ℝ) ≤ (3/2)^5)
    rw [Real.log_pow] at c
    norm_num at c
    exact c
  have h3 : (1:ℝ)/6 ≤ Real.log (3/2) := by
    have c := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)
    norm_num at c
    linarith
  have he := Real.log_le_sub_one_of_pos (by linarith : 0 < s / 6)
  rw [Real.log_div (by linarith : s ≠ 0) (by norm_num)] at he
  apply (Real.log_le_log_iff (B_pos h) (by norm_num : (0:ℝ) < 3/2)).mp
  rw [log_B h, div_le_iff₀ (by linarith : 0 < s - 1)]
  nlinarith

theorem radius_range {s : ℝ} (h : 6 ≤ s) : 0 < radius s ∧ radius s ≤ 1/48 := by
  unfold radius
  have hs : 0 < 8*s := by linarith
  exact ⟨one_div_pos.mpr hs, (div_le_iff₀ hs).mpr (by linarith)⟩

theorem exp_lower : (1:ℝ)/2 ≤ Real.exp (-2/3) := by
  have u : Real.exp (2/3) ^ 3 ≤ 2^3 := by
    have e := Real.exp_one_lt_d9
    have p := Real.exp_pos 1
    rw [← Real.exp_nat_mul, show (↑(3:ℕ):ℝ) * (2/3) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have v : Real.exp (2/3) ≤ 2 := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) u
  rw [neg_div, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) v

/-- Squared relative modulus, with no division at the moving evaluation point. -/
theorem tangent_bound {a b y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hb : |b| ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (1 + a - y)^2 + b^2 ≤ Real.exp (-2*y/3) * ((1+a)^2+b^2) := by
  have hb2 : b^2 ≤ 1 := by
    obtain ⟨l,u⟩ := abs_le.mp hb
    nlinarith
  have hd : 0 ≤ (1+a)^2+b^2 := by positivity
  by_cases h : y ≤ 2/3
  · have t : 2*(1+a)-y ≥ 2/3*((1+a)^2+b^2) := by nlinarith
    have v := mul_le_mul_of_nonneg_left t hy
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2*y/3)) hd)
    nlinarith
  · have u : 0 ≤ (1+2*y) := by linarith
    have p : 0 ≤ a*(8*y-2-a*(1+2*y)) := by
      apply mul_nonneg ha
      nlinarith [mul_le_mul_of_nonneg_right ha' u]
    have t : (1+a-y)^2+b^2 ≤ (5/6-y/3)*((1+a)^2+b^2) := by
      nlinarith [mul_le_mul_of_nonneg_left hb2 u, mul_nonneg
        (show 0 ≤ 1-y by linarith) (show 0 ≤ 6*y-2 by linarith)]
    apply t.trans
    apply mul_le_mul_of_nonneg_right _ hd
    have v := mul_le_mul exp_lower (Real.add_one_le_exp (2*(1-y)/3))
      (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, show -2/3+2*(1-y)/3=-2*y/3 by ring] at v
    linarith

theorem dist_square (x : ℝ) (z : ℂ) : ‖(x : ℂ) - z‖ ^ 2 = (x-z.re)^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem reg_den {s : ℝ} {z : ℂ} (hz : Regular s z) : 0 < ‖(1:ℂ) - z‖ := by
  have hn := Complex.abs_re_le_norm (1-z)
  rw [Complex.sub_re, Complex.one_re] at hn
  have := hz.2.1
  linarith [le_abs_self (1-z.re)]

theorem factor_nn (x : ℝ) (z : ℂ) : 0 ≤ factor x z :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem weight_ge {s : ℝ} {z : ℂ} (hz : Regular s z) : 1 ≤ weight z := by
  rw [weight, le_div_iff₀ (reg_den hz), one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have h1 := dist_square 1 z
  have h2 := dist_square (-1) z
  rw [Complex.ofReal_one] at h1
  rw [Complex.ofReal_neg, Complex.ofReal_one] at h2
  rw [h1, h2]
  nlinarith [hz.1]

theorem right_bound {z : ℂ} {x : ℝ} (hz : z.re ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hd : 0 < ‖1-z‖) : factor x z ≤ 1 := by
  rw [factor, div_le_iff₀ hd, one_mul]
  apply le_of_sq_le_sq _ hd.le
  have h := dist_square 1 z
  rw [Complex.ofReal_one] at h
  rw [dist_square, h]
  nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith)
    (show 0 ≤ 1+x-2*z.re by linarith)]

theorem left_decay {s : ℝ} {z : ℂ} {y : ℝ} (hz : Regular s z) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    factor (-1+y) z ≤ weight z * Real.exp (-y/3) := by
  rw [factor, weight, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (reg_den hz).le
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  have h := dist_square (-1) z
  rw [Complex.ofReal_neg, Complex.ofReal_one] at h
  rw [dist_square, mul_pow, h, sq (Real.exp _), ← Real.exp_add,
    show -y/3 + -y/3 = -2*y/3 by ring]
  have t := tangent_bound hz.1 hz.2.1 hz.2.2.1 hy hy'
  nlinarith

/-- Triangle inequalities locate markers and bound their denominators. -/
theorem marker_info {s : ℝ} {z : ℂ} (hs : 6 ≤ s) (hz : Marker s z) :
    z.re ≤ 1/2 ∧ 2-radius s ≤ ‖1-z‖ ∧ 0 < ‖1-z‖ := by
  have h := Complex.abs_re_le_norm (-1-z)
  rw [Complex.sub_re, Complex.neg_re, Complex.one_re] at h
  have lo := Complex.abs_re_le_norm (1-z)
  rw [Complex.sub_re, Complex.one_re] at lo
  unfold Marker at hz
  have := (radius_range hs).2
  have u := neg_le_abs (-1-z.re)
  have v := le_abs_self (1-z.re)
  exact ⟨by linarith, by linarith, by linarith⟩

def limitFactor (s y : ℝ) := (y + radius s)/(2-radius s)
def rate (s y : ℝ) := Real.log (B s) - y/3

theorem marker_decay {s : ℝ} {z : ℂ} {y : ℝ} (hs : 6 ≤ s) (hz : Marker s z)
    (hy : 0 ≤ y) : factor (-1+y) z ≤ limitFactor s y := by
  obtain ⟨hr,hu⟩ := radius_range hs
  apply div_le_div₀ (by linarith : 0 ≤ y + radius s) _ (by linarith : 0 < 2-radius s)
    (marker_info hs hz).2.1
  rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one,
      show (-1:ℂ)+(y:ℂ)-z = y+(-1-z) by ring]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
  exact add_le_add_left hz _

theorem regular_decay {s : ℝ} {z : ℂ} {y : ℝ} (hs : 6 ≤ s) (hz : Regular s z)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : factor (-1+y) z ≤ Real.exp (rate s y) := by
  apply (left_decay hz hy hy').trans
  rw [rate, sub_eq_add_neg, Real.exp_add, Real.exp_log (B_pos hs), neg_div]
  exact mul_le_mul_of_nonneg_right hz.2.2.2 (Real.exp_pos _).le

theorem limit_range {s y : ℝ} (hs : 6 ≤ s) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ limitFactor s y ∧ limitFactor s y ≤ 1 := by
  obtain ⟨hr,hu⟩ := radius_range hs
  have hd : 0 < 2 - radius s := by linarith
  unfold limitFactor
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩

theorem decay_max (u : ℝ) (hu : 0 ≤ u) :
    (u+1/8) * Real.exp (-(u/3)) ≤ 5/4 := by
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u/3 - 1))
    (Real.exp_pos 1).le
  rw [← Real.exp_add, show 1 + (u/3-1) = u/3 by ring] at e
  have um : u ≤ (9/8)*Real.exp (u/3) := by
    nlinarith [mul_nonneg hu
      (show 0 ≤ Real.exp 1 - 8/3 by linarith [Real.exp_one_gt_d9])]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (u/3)]

theorem limit_estimate {s y : ℝ} (hs : 6 ≤ s) (hy : 0 ≤ y) :
    limitFactor s y * Real.exp (s * rate s y) ≤ 1 := by
  have hp : 0 < s := by linarith
  have hd : 0 < 2-radius s := by linarith [(radius_range hs).2]
  have eq : s * rate s y = Real.log s + Real.log (B s) + -(s*y/3) := by
    rw [rate, log_B hs]
    field_simp [show s-1 ≠ 0 by linarith]
    ring
  rw [eq, Real.exp_add, Real.exp_add, Real.exp_log hp, Real.exp_log (B_pos hs),
    limitFactor, div_mul_eq_mul_div, div_le_iff₀ hd, one_mul]
  have es : (y+radius s)*s = s*y+1/8 := by
    unfold radius
    field_simp
    ring
  calc
    _ = B s * (((y+radius s)*s)*Real.exp (-(s*y/3))) := by ring
    _ ≤ (3/2)*(5/4) := by
      rw [es]
      exact mul_le_mul (B_le hs) (decay_max _ (mul_nonneg hp.le hy))
        (mul_nonneg (by nlinarith) (Real.exp_pos _).le) (by norm_num)
    _ ≤ _ := by linarith [(radius_range hs).2]

/-- Many markers may compensate an arbitrary integer ordinary count, including
the full list when the average slot size is nonintegral. -/
theorem many_limit {s y : ℝ} {r l : ℕ} (hs : 6 ≤ s) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hl : (l : ℝ) ≤ r*s) :
    limitFactor s y ^ r * Real.exp (rate s y) ^ l ≤ 1 := by
  obtain ⟨hn,hu⟩ := limit_range hs hy hy'
  by_cases h : rate s y ≤ 0
  · exact mul_le_one₀ (pow_le_one₀ hn hu) (pow_nonneg (Real.exp_pos _).le _)
      (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr h))
  have he : Real.exp (rate s y) ^ l ≤ Real.exp (s * rate s y) ^ r := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (le_of_not_ge h)
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg hn _)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hn (Real.exp_pos _).le) (limit_estimate hs hy)

end Ordinary
