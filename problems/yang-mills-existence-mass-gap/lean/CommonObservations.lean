import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common observations on temporal covers. These statements check
the algebra of the signed derivative and the two endpoint calculations.
The Gaussian and Wilson probability arguments are not axiomatized here. -/

namespace CommonObservations

/-- The Laplacian in a single repeated field retains off-diagonal
covariances. This is the contribution of one real coordinate. -/
theorem diagonal_score (j q m z c : ℝ) :
    -(j*q)/2 + j*m*z + (j*(q-m^2) + j*c)/2 =
      j*(m*z-m^2/2+c/2) := by
  ring

/-- Subtract the normalized derivatives before passing to any limit. -/
theorem signed_difference (k a b cross : ℝ) :
    k*(a*a-a^2/2) - k*(b*a-b^2/2+cross/2) =
      -(k/2)*(cross-(a-b)^2) := by
  ring

/-- Multiplicity of the small torus versus the connected k-fold cover. -/
theorem flat_factors (k n z : ℝ) :
    k*((n+3)*z) - (k*n+3)*z = 3*(k-1)*z := by
  ring

/-- Common bulk and projected Gaussian terms cancel. The twist
contribution has positive sign on the cover determinant. -/
theorem endpoint (k n z bulk projection d dc : ℝ) :
    k*((n+3)*z + bulk + projection/2 - d/2) -
      ((k*n+3)*z + k*bulk + (k*projection)/2 - dc/2) =
    3*(k-1)*z + (dc-k*d)/2 := by
  ring

/-- Upper domination for likelihoods with a centered signal. -/
theorem domination (noise signal : ℝ) :
    noise * signal - signal^2/2 ≤ noise^2 - signal^2/4 := by
  nlinarith [sq_nonneg (noise - signal/2)]

/-- Pressure compared with the trace using identical ground factors. -/
theorem compare_trace {k t u : ℝ} (z : ℝ) (hu : 0 ≤ u) (ht : u ≤ t) :
    (k-1)*t ≤ k*(z+t) - (k*z+u) ∧
      k*(z+t) - (k*z+u) ≤ k*t := by
  constructor <;> linarith

/-- A local uniform comparison of the two posterior means. -/
theorem mean_error {a b h r : ℝ} (ha : |a-h| ≤ r) (hb : |b-h| ≤ r) :
    (a-b)^2 ≤ 4*r^2 := by
  rw [abs_le] at ha hb
  have h1 : 0 ≤ 2*r-(a-b) := by linarith
  have h2 : 0 ≤ 2*r+(a-b) := by linarith
  nlinarith [mul_nonneg h1 h2]

/-- If the conditional gauge error is cubic in the Gaussian scale,
its squared error is cubic in the precision. -/
theorem cubic_error (a x s : ℝ) (hs : x^2 = s) :
    (a*x^3)^2 = a^2*s^3 := by
  rw [← hs]
  ring

/-- The power loss from summing a fourth-moment bound in physical
four-volume is exactly the fourth power of the precision-to-mesh ratio. -/
theorem lower_window (t a h P : ℝ) (hh : h ≠ 0) (hp : P ≠ 0) :
    (t*P^3/h^4) * a^4 / (P^3) = t*(a/h)^4 := by
  field_simp
  ring

/-- One local integration in the bound for the Lipschitz constants
sends no more than half the mass to adjacent links. -/
theorem update_mass {x total q d : ℝ} (hx : 0 ≤ x) (hq : d*q ≤ 1/2) :
    total - x + d*q*x ≤ total - x/2 := by
  linarith only [mul_le_mul_of_nonneg_right hq hx]

end CommonObservations

#print axioms CommonObservations.diagonal_score
#print axioms CommonObservations.signed_difference
#print axioms CommonObservations.flat_factors
#print axioms CommonObservations.endpoint
#print axioms CommonObservations.domination
#print axioms CommonObservations.compare_trace
#print axioms CommonObservations.mean_error
#print axioms CommonObservations.cubic_error
#print axioms CommonObservations.lower_window
#print axioms CommonObservations.update_mass
