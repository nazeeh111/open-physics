import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Algebraic steps of "Positive light ray integrals and negative spacetime
averages of conserved tensors".  The integrations, regularity and flux
laws in this paper are analytic arguments, outside these lemmas.
-/
namespace PositiveRays

/-- Contract the normal and tangential plane integrals on the null line. -/
theorem plane (x f : ℝ) :
    f - 2*x*(x*f) + x^2*(x^2*f) + (1-x^2)*((1-x^2)*f/2) =
      3/2*(1-x^2)^2*f := by ring

/-- Moment conversion under the radial inverse map. -/
theorem marginal (mass second : ℝ)
    (h0 : 2/3*(mass+second) = 1)
    (h2 : 2/3*second = 1/3) :
    mass = 1 ∧ 2*second = 1 := by
  constructor <;> linarith

/-- Exact geometric slack for any spacetime point on a null ray.
  w denotes speed squared. -/
theorem radiusIdentity (u t w : ℝ) :
    w*u^2 - (1-w)*(w*t^2-(t-u)^2) = ((1-w)*t-u)^2 := by ring

/-- At a point on the ray with maximal allowed speed squared w,
  the squared transverse distance y is no larger than w*u²/(1-w). -/
theorem radiusBound (y u t w : ℝ) (hw : w ≤ 1)
    (h : y+(t-u)^2 ≤ w*t^2) :
    (1-w)*y ≤ w*u^2 := by
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-w by linarith)
  linarith [radiusIdentity u t w, sq_nonneg ((1-w)*t-u)]

/-- The normalized second moment constraint requires w ≥ 1/2. -/
theorem speed (w second : ℝ) (moment : second = 1)
    (support : (1-w)*second ≤ w) :
    1/2 ≤ w := by
  rw [moment] at support
  linarith

/-- The temporal and spatial coefficients of the quadratic flux. -/
theorem conformal (x z u : ℝ) :
    2*(-u-z)*(-u) - (u^2-x) = u^2+2*u*z+x ∧
    2*(-u-z)*z - (u^2-x) = -u^2 -2*u*z -2*z^2+x := by
  constructor <;> ring

/-- The signs hold simultaneously at both endpoints. -/
theorem endpoint (energy k omega : ℝ) (hk : k < energy)
    (ha : -k ≤ omega) (hb : omega ≤ k) :
    k/2 < energy+omega/2 ∧ k/2 < energy-omega/2 := by
  constructor <;> linarith

/-- Cancellation does not require an upper bound on the initial moment. -/
theorem virial (b t c : ℝ) :
    (b-1)^2 + (t^2+c) - (((t-b)^2+c)+((t+b)^2+c))/2 = 1-2*b := by
  ring

#print axioms plane
#print axioms marginal
#print axioms radiusIdentity
#print axioms radiusBound
#print axioms speed
#print axioms conformal
#print axioms endpoint
#print axioms virial
end PositiveRays
