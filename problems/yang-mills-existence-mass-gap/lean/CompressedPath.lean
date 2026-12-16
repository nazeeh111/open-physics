import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite implications in Local comparisons for spatial gradients on Wilson
time strips. No analytic comparison of conditional operators or infinite
volume estimates is assumed as a new axiom.
-/

namespace CompressedPath

/-- Scalar bond precision written as a left variance and innovation. -/
theorem precision (x y r : ℝ) (hr : r^2 < 1) :
    x^2 + (y-r*x)^2 / (1-r^2) =
      (x^2+y^2-2*r*x*y)/(1-r^2) := by
  have h : 0 < 1-r^2 := by linarith
  field_simp
  ring

/-- The coefficient remaining from a positive scalar pair correlation. -/
theorem node_weight (r : ℝ) (hr : 0 ≤ r) :
    2/(1+r) - 1 = (1-r)/(1+r) := by
  have h : 0 < 1+r := by linarith
  field_simp
  ring

/-- The exact scalar form of the dual completion of squares. -/
theorem dual_completion (v g a : ℝ) (ha : 0 < a) :
    v^2/a - 2*v*g + a*g^2 = (v-a*g)^2/a := by
  field_simp
  ring

/-- A quadratic recursion telescopes without a sign condition on
the intermediate potentials. -/
theorem telescoping (q d : ℕ → ℝ) (h : ∀ i, q (i+1) ≤ d i + q i)
    (n : ℕ) : q n ≤ (∑ i ∈ Finset.range n, d i) + q 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, h n]

/-- A projected coefficient between zero and one supplies the two
Gram matrix losses needed at interior nodes. -/
theorem overlap (z : ℝ) (hz : 0 < z) (hu : z ≤ 1) :
    z ≤ 1-((1-z)/(1+z))^2 := by
  have hp : 0 < 1+z := by linarith
  have hs : (1+z)^2 ≤ 4 := by nlinarith
  rw [div_pow, le_sub_comm]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  linarith only [mul_le_mul_of_nonneg_left hs hz.le]

/-- The conditional mean correction and two residuals at a node. -/
theorem node_distance (z T x a b c : ℝ) (hz : 0 < z) (hu : z ≤ 1)
    (hT : 0 ≤ T) (h1 : z^2 * (x+a)^2 ≤ T)
    (h2 : z^2*a^2 ≤ T) (h3 : z*b ≤ T) (h4 : z*c ≤ T) :
    z^2*x^2 + z^3*(b+c)/2 ≤ 5*T := by
  have hx : z^2*x^2 ≤ 4*T := by
    linarith only [h1,h2,sq_nonneg (z*(x+2*a))]
  have ht : z^2*T ≤ T := by
    have hs : z^2 ≤ 1 := by nlinarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hT
  linarith only [hx,ht,mul_le_mul_of_nonneg_left h3 (sq_nonneg z),
    mul_le_mul_of_nonneg_left h4 (sq_nonneg z)]

/-- Counting the three connecting paths in a theta graph. -/
theorem theta_count (l : ℕ) :
    l + (l+4) + (l+4) = (3*l+7)+1 := by
  ring

/-- A gap in the projected exponent after absorbing the Haar ball cost. -/
theorem projected_cost (β D b C : ℝ) (hd : 0 ≤ D)
    (h : 4*C ≤ β*b) :
    3*((2/3-b/2)*β*D+C*D) ≤ (2-3*b/4)*β*D := by
  linarith only [mul_le_mul_of_nonneg_right h hd]

/-- Exact mismatch cancellation in the asymmetric two-state model. -/
theorem tie (t : ℝ) (ht : 0 < t) :
    2 + 2*(2*t/(3*(1+t^2)))*((2+t)/2 - (2+t)/t -
       (1+2*t) + (1+2*t)/(2*t)) = 0 := by
  have hp : 0 < 1+t^2 := by positivity
  field_simp
  ring

/-- The longitudinal factor from the aggregate product law. -/
theorem longitudinal (D R : ℝ) (h : R*D ≤ 1-R^2) :
    D - 1 + R^2 ≤ (1-R)*D := by
  linarith

/-- The split estimate for the single-success and multiple-success parts. -/
theorem residual (R a b w : ℝ) (hr : 0 ≤ R) (hb : 0 ≤ b)
    (ha : (1-R)*a ≤ 7*w) (hw : b ≤ w) :
    (1-R)*(a+b) ≤ 8*w := by
  linarith only [ha,hw,mul_nonneg hr hb]

/-- Completing the square with two neighboring incident bonds. -/
theorem two_neighbors (a x w : ℝ) :
    x^2 ≤ (1+2*a^2)*((x-a*w)^2+w^2/2) := by
  linarith only [sq_nonneg ((1+2*a^2)*w-2*a*x)]

/-- A uniform rational majorant in the scalar Hermite comparison. -/
theorem scalar_chain (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (1+r^2)/(1+r)^2 ≤ 2/(2+r) := by
  have h1 : 0 < 1+r := by linarith
  have h2 : 0 < 2+r := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos h1) h2]
  have hs : r^2 ≤ 3 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hs hr]

/-- The optimal scalar coefficient in inverse kinetic units. -/
theorem calibration (r : ℝ) (hr : 0 < r) (hu : r < 1) :
    (1-r)/(1+r)/(r/(1-r^2)) = (1-r)^2/r := by
  have h1 : 0 < 1+r := by linarith
  have h2 : 0 < 1-r^2 := by nlinarith
  field_simp
  ring

#print axioms precision
#print axioms node_weight
#print axioms dual_completion
#print axioms telescoping
#print axioms overlap
#print axioms node_distance
#print axioms theta_count
#print axioms projected_cost
#print axioms tie
#print axioms longitudinal
#print axioms residual
#print axioms two_neighbors
#print axioms scalar_chain
#print axioms calibration

end CompressedPath
