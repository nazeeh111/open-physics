import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic implications in "Power decay of shifted thermal traces with
energy in the forward cone". This file treats the finite scalar and
differential identities after the analytic inputs in the paper. The
measure representation and limiting traces are not formalized here.
-/

namespace ConePowers

/-- The coefficient of an energy on a future directed ray. -/
theorem ray_nonnegative (E p : ℝ) (h : |p| ≤ E) : 0 ≤ E + p := by
  linarith only [h, neg_le_abs p]

/-- Relating radius to time on a ray with t − v held fixed. -/
theorem cone_radius (t c : ℝ) : t^2 - (t-c)^2 = 2*c*t - c^2 := by
  ring

/-- Finite comparison before passing to null rays in Theorem 1.1. -/
theorem radial_comparison (r s c F G : ℝ) (hr : 0 < r)
    (hs : 0 < s) (hc : 0 < c)
    (h : (s*s+c*c)/(2*c)*(G/s) ≤ (r*r+c*c)/(2*c)*(F/r)) :
    (s+c*c/s)*G ≤ (r+c*c/r)*F := by
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*c by positivity)
  have h2 (v X : ℝ) (hv : 0 < v) :
      2*c*((v*v+c*c)/(2*c)*(X/v))=(v+c*c/v)*X := by
    rw [← mul_assoc, mul_div_cancel₀ _ (show 2*c ≠ 0 by positivity)]
    have h3 : v*(X/v) = X := mul_div_cancel₀ X hv.ne'
    rw [add_mul, add_mul, mul_assoc v v, h3, div_mul_eq_mul_div, mul_div_assoc]
  rw [h2 s G hs, h2 r F hr] at h1
  exact h1

/-- Each integrated derivative has a strictly positive remaining exponent. -/
theorem power_margin (d : ℝ) (hd : 1 ≤ d) (n k : ℕ) (h : k ≤ n) :
    0 < 3 + n*d - 2 - (k : ℝ) := by
  have hk : (k : ℝ) ≤ n := Nat.cast_le.mpr h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith only [hk, mul_le_mul_of_nonneg_left hd hn]

/-- The logarithmic margin for the added levels through the crossover time. -/
theorem compensation_before (P g D T t : ℝ) (hg : 0 ≤ g)
    (ht : t ≤ T) (hT : T*g=P*g+D+1) :
    P*g+D+3 ≤ 2*(P*g+D+2) - t*g := by
  linarith only [hT, mul_le_mul_of_nonneg_right ht hg]

/-- The residual old levels are exponentially smaller than the vacuum. -/
theorem compensation_after (P g D T t : ℝ) (hg : 0 ≤ g)
    (ht : T ≤ t) (hT : T*g=P*g+D+1) :
    D - (t-P)*g ≤ -1 := by
  linarith only [hT, mul_le_mul_of_nonneg_right ht hg]

/-- Product-rule identity of Proposition 5.1 after substituting the
scaled second derivative t² C. -/
theorem entropy_identity (t f df ddf : ℝ) :
    3*t^2*(f-t*df) + t^3*(df-(df+t*ddf))
      = -(t^2)*(t^2*ddf+3*t*df-3*f) := by
  ring

/-- The logarithmic second-moment test on the power profiles. -/
theorem power_difference (a : ℝ) :
    a*(a+1) - 3*(a+1) = (a+1)*(a-3) := by
  ring

theorem power_obstruction (a : ℝ) (hl : 1 ≤ a) (hu : a < 3) :
    a*(a+1) - 3*(a+1) < 0 := by
  rw [power_difference]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- The boost vector field annihilates the squared mass. -/
theorem boost_invariant (E p : ℝ) : p*(2*E) + E*(-2*p) = 0 := by
  ring

#print axioms ray_nonnegative
#print axioms cone_radius
#print axioms radial_comparison
#print axioms power_margin
#print axioms compensation_before
#print axioms compensation_after
#print axioms entropy_identity
#print axioms power_difference
#print axioms power_obstruction
#print axioms boost_invariant

end ConePowers
