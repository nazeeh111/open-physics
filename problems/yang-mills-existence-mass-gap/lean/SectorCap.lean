import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Algebraic and Hilbert estimates in "Weighted energy bounds for local fields
from vacuum measurements". Harmonic measure, field domains, stress charges
and the state-counting applications are outside these formal results.
-/

namespace SectorCap

/-- The cubic log increment pays a quadratic price on the base point
and a cubic price on the increment. -/
theorem cubic_increment (u v : ℝ) (hv : 0 ≤ v) :
    (u + v)^3 - u^3 ≤ 5 * u^2 * v + 3 * v^3 := by
  nlinarith only [mul_nonneg hv (sq_nonneg (u-v)),
    mul_nonneg (sq_nonneg u) hv, pow_nonneg hv 3]

/-- For h=8n and n=r² the chord weight r/h is exactly large enough
to erase a linear loss when the logarithmic budget is K n r. -/
theorem chord_absorption (r C K : ℝ) (hr : 0 < r)
    (hK : 8 * (C + 16) ≤ K) :
    C * r^2 - r / (8*r^2) * (K * r^2 * r) ≤ -2 * (8*r^2) := by
  have h : r / (8*r^2) * (K * r^2 * r) = K * r^2 / 8 := by
    field_simp
    ring
  rw [h]
  linarith [mul_le_mul_of_nonneg_right hK (sq_nonneg r)]

/-- The same r pays the cubic locality threshold with b = 2s. -/
theorem radius_budget (r : ℝ) (hr : 1 ≤ r) :
    (1 + 2 * (1+r))^3 ≤ 125 * r^2 * r := by
  have h : 1 + 2 * (1+r) ≤ 5*r := by linarith
  have h0 : 0 ≤ 1 + 2 * (1+r) := by linarith
  calc
    _ ≤ (5*r)^3 := pow_le_pow_left₀ h0 h _
    _ = _ := by ring

/-- With q=e^{-h}, a failed component of norm q² and a discarded
component of norm below q/8 leave under half the retained norm. -/
theorem projection_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (v w : E) (q : ℝ)
    (contract : ∀ x, ‖T x‖ ≤ ‖x‖) (hq : 0 < q) (hsmall : q < 1/8)
    (hfailed : ‖T v‖ ≤ q^2)
    (hcut : ‖w-v‖ ≤ q/8) (hretained : q/2 ≤ ‖w‖) :
    ‖T w‖ < ‖w‖/2 := by
  have h : ‖T (w-v)‖ ≤ q/8 := le_trans (contract _) hcut
  calc
    ‖T w‖ = ‖T (w-v) + T v‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖T (w-v)‖ + ‖T v‖ := norm_add_le _ _
    _ < _ := by nlinarith only [h, hfailed, hretained,
      mul_lt_mul_of_pos_right hsmall hq]

/-- The exponent at order n ≤ K d² u², d=√δ, is absorbed in the
cubic log loss as soon as the scaled coefficient is small. -/
theorem cubic_absorption (u d k a C : ℝ)
    (hu : 0 ≤ u) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hscale : a ≤ k * d * u)
    (hsmall : C*k^3*d ≤ 1/2) :
    -(d^2 * u^3)/2 + C*a^3 ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hscale 3) hC
  have h' := mul_le_mul_of_nonneg_right hsmall
    (mul_nonneg (sq_nonneg d) (pow_nonneg hu 3))
  nlinarith only [h,h']

/-- Exact cubic maximizer. Hence every real envelope order for which
the vacuum norm is finite can also be used on the operator side. -/
theorem cubic_sup (n d t a : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hcritical : 3 * d * a^2 = 2 * n) :
    n*t - d*t^3/2 ≤ n*a - d*a^3/2 := by
  have h := mul_nonneg (mul_nonneg hd (show 0 ≤ t + 2*a by positivity))
    (sq_nonneg (t - a))
  nlinarith only [h, congrArg (fun x : ℝ => x * (a - t)) hcritical]

#print axioms cubic_sup
#print axioms cubic_increment
#print axioms chord_absorption
#print axioms radius_budget
#print axioms projection_error
#print axioms cubic_absorption
end SectorCap
