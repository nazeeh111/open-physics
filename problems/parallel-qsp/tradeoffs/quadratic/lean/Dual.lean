import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Algebraic inequalities in the two-perturbation minimax argument.
The analytic reductions and the support-polynomial certificates are separate.
The statements use cleared denominators. -/

namespace QuadraticCost

/-- If M dominates the three entries of the scalar cost, subtracting the
average leaves at least the contribution of a three-way tie. -/
theorem scalar_bound {m a b Q z t M : ℝ} (hm : 1 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : m*t ≤ M) (h2 : z ≤ M)
    (h3 : -m*a*t-b*z+Q ≤ M) :
    (m-1)*Q ≤ m*(1+a+b)*(M-t) := by
  have bound : Q ≤ (1+a+b)*M := by
    linarith only [h3, mul_le_mul_of_nonneg_left h1 ha,
      mul_le_mul_of_nonneg_left h2 hb]
  have h4 : 0 ≤ 1+a+b := by positivity
  linarith only [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_left h1 h4]

/-- Difference of the two tests for a linear residual. -/
theorem linear_gap {b d J x w : ℝ}
    (hr : 0 ≤ 2*J*(w+x)+b) (hm : 2*J*w+b+d ≤ 0) :
    d ≤ 2*J*x := by
  linarith

/-- Interpolating the quadratic from its two outer test values gives the
necessary gap at the middle test. The two distances are positive. -/
theorem quadratic_gap {a b d J x y w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : 0 ≤ 3*J*(w-y)^2+a*(w-y)+b)
    (hr : 0 ≤ 3*J*(w+x)^2+a*(w+x)+b)
    (hm : 3*J*w^2+a*w+b+d ≤ 0) : d ≤ 3*J*x*y := by
  apply le_of_mul_le_mul_left _ (add_pos hx hy)
  linarith only [mul_nonneg hx.le hl, mul_nonneg hy.le hr,
    mul_nonpos_of_nonneg_of_nonpos (add_pos hx hy).le hm]

/-- A division-free three-term arithmetic-geometric mean inequality. -/
theorem product_bound {x y X : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : 0 ≤ X) :
    6*X*x*y ≤ (2*x+y)*x*y + 4*X^3 := by
  rcases le_total (2*x+y) (6*X) with h|h
  · have h1 : 0 ≤ (6*X-(2*x+y))*(2*x-y)^2 :=
      mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)
    have h2 : 0 ≤ (2*x+y-4*X)^2*(2*x+y+2*X) := by positivity
    linarith only [h1, h2]
  · linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy,
      pow_nonneg hX 3]

/-- The degree-six lower bound after clearing the positive spacing x.
Here d is the gap between the two support tests. -/
theorem six_minimum {c x X s d J g : ℝ} (hc : 0 ≤ c) (hx : 0 < x)
    (hg : x^2+s ≤ g*x) (hJ : d ≤ 2*J*x)
    (hX : 2*c*X^2 = 2*c*s+d) :
    2*c*X ≤ c*g+J := by
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_left hg hc, hJ, hX,
    mul_nonneg hc (sq_nonneg (x-X))]

/-- The degree-eight lower bound, including the cubic spacing constraint. -/
theorem eight_minimum {c x y X s d J g : ℝ} (hc : 0 ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hX : 0 ≤ X)
    (hg : (2*x+y)*x*y+s ≤ g*x*y) (hJ : d ≤ 3*J*x*y)
    (hroot : 12*c*X^3 = 3*c*s+d) :
    6*c*X ≤ c*g+J := by
  apply le_of_mul_le_mul_right _ (mul_pos hx hy)
  linarith only [mul_le_mul_of_nonneg_left hg hc, hJ, hroot,
    mul_le_mul_of_nonneg_left (product_bound hx.le hy.le hX) hc]

/-- Residual in the degree-six matching construction. -/
theorem six_residual (c p X t : ℝ) :
    2*c*X^2-2*c*t*(p-t)-2*(c*(2*X-p))*t = 2*c*(t-X)^2 := by
  ring

/-- Residual in the degree-eight matching construction. -/
theorem eight_residual (c p X t : ℝ) :
    12*c*X^3-3*c*t*(p-t)*(3*X-t)-3*(c*(3*X-p))*t*(3*X-t) =
    3*c*(t-X)^2*(4*X-t) := by
  ring

#print axioms scalar_bound
#print axioms linear_gap
#print axioms quadratic_gap
#print axioms product_bound
#print axioms six_minimum
#print axioms eight_minimum
#print axioms six_residual
#print axioms eight_residual

end QuadraticCost
