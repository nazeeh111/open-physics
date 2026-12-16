import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite arithmetic in Gauge estimates on open slabs of Wilson lattices
with a short circle. The geometric construction, Gaussian inequalities,
operator estimates and limits are proved analytically in the paper.
-/

namespace SeamSlab

/-- Complete copies in a reflected cube. -/
theorem complete (n H p : ℝ) (h : 4*n ≤ H)
    (hp : H < 2*n*(p+1)) : H ≤ 4*n*p := by
  linarith

/-- Taking the cheapest forward segment. -/
theorem cheapest (n H p A J : ℝ) (hH : 0 < H) (hn : 0 ≤ n)
    (hA : 0 ≤ A) (hp : H ≤ 4*n*p) (h : p*A ≤ J) :
    A ≤ 4*n*J/H := by
  apply (le_div_iff₀ hH).mpr
  linarith only [mul_le_mul_of_nonneg_right hp hA,
    mul_le_mul_of_nonneg_left h hn]

/-- Endpoint displacement preserves a gap between distinct time intervals. -/
theorem separation (u v s a b : ℝ) (h : u+4*s < v)
    (ha : a ≤ u+s) (hb : v-s ≤ b) :
    a+2*s < b := by linarith

/-- An auxiliary shift disperses the straight part of the path. -/
theorem fan (s h : ℝ) (hh : 0 < h) (hs : s ≤ h^2) :
    s/h + 2*h ≤ 3*h := by
  have h1 : s/h ≤ h := (div_le_iff₀ hh).mpr (by linarith)
  linarith

/-- The total activation cost is bounded using the multiplicity of a copy. -/
theorem lift_cost (n H w y : ℝ) (hy : 0 ≤ y) (hw : n*w ≤ H) :
    n*(w*y) ≤ H*y := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw hy

/-- Summation for geometric dyadic profiles. -/
theorem geometric (x : ℝ) (n : ℕ) :
    (1-x)*(∑ j ∈ Finset.range n, x^j) = 1-x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- A two-scale instance of the pooling step. -/
theorem pool (x y r s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    3*(x+y)^3 + 3*(r+s)^3 ≤
    12*(x^3+r^3)+12*(y^3+s^3) := by
  linarith only [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y)),
    mul_nonneg (add_nonneg hr hs) (sq_nonneg (r-s))]

/-- Scaling the first-moment exponent. -/
theorem charge (a s q : ℝ) (hs : 0 < s)
    (ha : 0 ≤ a) (h : a*q^2 ≤ 1) :
    a^2*(q/s)^2 ≤ a/s^2 := by
  have h1 := mul_le_mul_of_nonneg_left h ha
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h1]) (by positivity)

/-- Mixed faces per unit of tangential volume. -/
theorem faces (n : ℝ) (h : 1 ≤ n) : 3*n+2 ≤ 5*n := by
  linarith

/-- A small-ball estimate gives a lower contribution to the mean. -/
theorem mean (b p c y : ℝ) (hb : 0 < b) (hc : 0 ≤ c)
    (hp : c ≤ p) (h : c*p ≤ b*y) : c^2/b ≤ y := by
  apply (div_le_iff₀ hb).mpr
  linarith only [h,mul_le_mul_of_nonneg_left hp hc]

/-- Completing the square for the exponential tilt. -/
theorem tilt (a u t : ℝ) (ha : 0 < a) :
    t*u-a*u^2 ≤ t^2/(4*a) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
  linarith only [sq_nonneg (2*a*u-t)]

/-- The cost of classifying low-cost paths by the negative exponential. -/
theorem low_gate (s D c : ℝ) (h : s ≤ c*D/2) :
    s-c*D ≤ -c*D/2 := by
  linarith only [h]

#print axioms complete
#print axioms cheapest
#print axioms separation
#print axioms fan
#print axioms lift_cost
#print axioms geometric
#print axioms pool
#print axioms charge
#print axioms faces
#print axioms mean
#print axioms tilt
#print axioms low_gate
end SeamSlab
