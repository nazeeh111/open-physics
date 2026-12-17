import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite inequalities in "Curvature and the response to noisy Wilson line observations".
The conditional probability estimates, thermodynamic limits and analytic inputs
are not part of this scalar formalization.
-/
namespace GaugeResponse

theorem chord_power (w : ℝ) (h0 : 0 ≤ w) (h2 : w ≤ 2) :
    w^2 ≤ 2*w := by
  linarith only [mul_le_mul_of_nonneg_right h2 h0]

theorem radius_exponents (R : ℝ) (h : 20 ≤ R) :
    2 < (R-1)/4 ∧ 3 < (R-1)/2 := by
  constructor <;> linarith only [h]

theorem terminal_exponents (m R : ℝ) (hm : 128 ≤ m) (hr : m/4-1 ≤ R) :
    m/5 ≤ R-1 ∧ m/32 ≤ (R-1)/4 ∧ 4 ≤ m/32 := by
  exact ⟨by linarith only [hr, hm], by linarith only [hr, hm],
         by linarith only [hm]⟩

/-- The second use of entropy, after gauge integration. Constants are
absorbed by renormalizing the inputs of this inequality. -/
theorem entropy_refinement (n t s δ D W : ℝ)
    (hn : 0 ≤ n) (ht : 0 ≤ t) (hs : s^2 ≤ 1)
    (hd : D ≤ n*(s^2*t + δ)) (hw : W ≤ t*(n*t + D)) :
    W ≤ n*(2*t^2+t*δ) := by
  have h1 := mul_le_mul_of_nonneg_left hd ht
  have h2 := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ n*t^2 by positivity)
  linarith only [hw, h1, h2]

theorem mean_error (n t s δ W : ℝ)
    (hn : 0 ≤ n) (ht : 0 ≤ t) (hu : t ≤ 1) (hs : 0 ≤ s)
    (hsu : s ≤ 1) (hd : 0 ≤ δ) (hw : W ≤ n*(2*t^2+t*δ)) :
    s^3*W+n*δ ≤ 2*n*(s^3*t^2+δ) := by
  have h1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ s^3 by positivity)
  have h2 : s^3 ≤ (1:ℝ)^3 := pow_le_pow_left₀ hs hsu 3
  have h3 : s^3*t ≤ (1:ℝ)^3*1 :=
    mul_le_mul h2 hu ht (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ n*δ by positivity)
  linarith only [h1, h4]

/-- Completing the square for the derivative of the averaged log kernel. -/
theorem derivative_identity (x y c : ℝ) :
    x*y - y^2/2 + c/2 = (x^2-(y-x)^2+c)/2 := by ring

/-- Difference between the normalized and fixed-background derivatives. -/
theorem reverse_orientation (x y z a b : ℝ) :
    (x*y-y^2/2+a/2) - (x*z-z^2/2+b/2)
      = ((z-x)^2-(y-x)^2+a-b)/2 := by ring

theorem square_constants :
    4*((4:ℝ)^3/(4:ℝ)^6)=1/16 ∧
    4*((4:ℝ)^3/(4:ℝ)^6)/2/4=1/128 := by
  constructor <;> ring

/-- Scaling the contribution of the integrated cubic precision bound. -/
theorem precision_scale (s t q h b : ℝ) (hq : 0 < q) (hb : 0 < b)
    (hh : 0 < h) :
    t/(h*q)^4 * s^4*(q/b)^2 = t*s^4/(h^4*b^2*q^2) := by
  field_simp
  ring

/-- Two positive exponents for the sparse observation cutoff. -/
theorem sparse_exponents :
    (1:ℝ)/2 + 1/8/2 = 9/16 ∧ -(1:ℝ)/8/2 = -1/16 := by
  constructor <;> ring

/-- A product-sign comparison via the triangle inequality and
a nontrivial separation event for independent backgrounds. -/
theorem sign_separation (tv c x a : ℝ) (hc : 0 < c) (hx : 0 < x)
    (ha : 0 < a) (h : a*c*x ≤ 2*tv) : 0 < tv := by
  have hp : 0 < a*c*x := by positivity
  linarith only [hp,h]

#print axioms chord_power
#print axioms radius_exponents
#print axioms terminal_exponents
#print axioms entropy_refinement
#print axioms mean_error
#print axioms derivative_identity
#print axioms reverse_orientation
#print axioms square_constants
#print axioms precision_scale
#print axioms sparse_exponents
#print axioms sign_separation

end GaugeResponse
