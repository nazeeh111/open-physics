import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite-scale real inequalities in "Relative decay of the stress trace and
three null fluxes". The parameter d is δ / (L - 1). For the absorption
step use s = √h. Logarithmic growth at s comes from the stress measure.
The spectral and analytic estimates, including bounds on the fluxes, are
inputs. This file proves no claim about a Yang--Mills vacuum.
-/

namespace RelativeTrace

open Real Set

/-- A far chord also bounds the logarithm at all earlier scales. -/
theorem earlier {U : ℝ → ℝ} {s h L d : ℝ} (hu : ConcaveOn ℝ (Ici 1) U)
    (h₁ : 1 ≤ s) (h₂ : s < h) (hl : 1 < L) (hd : 0 ≤ d)
    (hn : 0 ≤ U h) (hg : (L - d * (L - 1)) * U h ≤ U (L * h)) :
    h * U s ≤ (s + d * h) * U h := by
  have hp : 0 < h := by linarith
  have hlh : h < L * h := by nlinarith
  have hz : L * h ∈ Ici (1 : ℝ) := by
    exact le_trans h₁ (h₂.trans hlh).le
  have hs := hu.slope_anti_adjacent (show s ∈ Ici 1 from h₁) hz h₂ hlh
  rw [div_le_div_iff₀ (sub_pos.mpr hlh) (sub_pos.mpr h₂)] at hs
  have hm := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr h₂.le)
  have hp' : 0 ≤ (L - 1) * d * s * U h :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) hd)
      (by linarith : 0 ≤ s)) hn
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  linarith only [hm, hs, hp']

/-- The corresponding lower chord at an intermediate dilation. -/
theorem middle {U : ℝ → ℝ} {h K L d : ℝ} (hu : ConcaveOn ℝ (Ici 1) U)
    (hh : 1 ≤ h) (hk : 1 < K) (hl : K < L)
    (hg : (L - d * (L - 1)) * U h ≤ U (L * h)) :
    (K - d * (K - 1)) * U h ≤ U (K * h) := by
  have hp : 0 < h := by linarith
  have hkh : h < K * h := by nlinarith
  have hkl : K * h < L * h := mul_lt_mul_of_pos_right hl hp
  have hz : L * h ∈ Ici (1 : ℝ) := le_trans hh (hkh.trans hkl).le
  have hs := hu.slope_anti_adjacent (show h ∈ Ici 1 from hh) hz hkh hkl
  rw [div_le_div_iff₀ (sub_pos.mpr hkl) (sub_pos.mpr hkh)] at hs
  have hm := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hkh.le)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hkh.trans hkl))
  linarith only [hm, hs]

/-- A fixed polynomial loss at a good scale is absorbed at that scale. -/
theorem absorb {U : ℝ → ℝ} {s h L d c : ℝ} (hu : ConcaveOn ℝ (Ici 1) U)
    (h₁ : 1 ≤ s) (h₂ : s < h) (hl : 1 < L) (hd : 0 ≤ d)
    (hn : 0 ≤ U h) (hg : (L - d * (L - 1)) * U h ≤ U (L * h))
    (small : s ≤ d * h) (base : 3 * log h ≤ 2 * U s) (cost : 28 * d ≤ 3 * c) :
    h ^ 6 * exp (-(c * U h)) ≤ 1 / h := by
  have hp : 0 < h := by linarith
  have hpre := earlier hu h₁ h₂ hl hd hn hg
  have hs : U s ≤ 2 * d * U h := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hpre, mul_le_mul_of_nonneg_right small hn]
  have hlower : 7 * log h ≤ c * U h := by
    linarith only [base, hs, mul_le_mul_of_nonneg_right cost hn]
  have hseven : h ^ 7 = exp (7 * log h) := by
    simpa only [Nat.cast_ofNat, exp_log hp] using (exp_nat_mul (log h) 7).symm
  rw [le_div_iff₀ hp, show h ^ 6 * exp (-(c * U h)) * h =
    h ^ 7 * exp (-(c * U h)) by ring, hseven, ← exp_add, exp_le_one_iff]
  linarith only [hlower]

/-- The compact disk identity with separate errors for total and quadratic flux. -/
theorem flux {h p a b i r s : ℝ} (hi : i = 9 * h ^ 2 * a - b)
    (ha : |a - p| ≤ r) (hb : |b - 16 * h ^ 2 * p| ≤ s) :
    |i + 7 * h ^ 2 * p| ≤ 9 * h ^ 2 * r + s := by
  rw [show i + 7 * h ^ 2 * p =
      9 * h ^ 2 * (a - p) - (b - 16 * h ^ 2 * p) by rw [hi]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 9 * h ^ 2 by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) hb

end RelativeTrace

#print axioms RelativeTrace.absorb
#print axioms RelativeTrace.earlier
#print axioms RelativeTrace.flux
#print axioms RelativeTrace.middle
