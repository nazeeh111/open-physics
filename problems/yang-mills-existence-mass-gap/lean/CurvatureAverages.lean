import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Algebraic checks in the curvature averages paper. The hypotheses of the
neighborhood argument and all limiting statements remain analytic.
-/

namespace CurvatureAverages

/-- Recover the missing third forward edge in a plaquette with word
a b c⁻¹ d⁻¹. This applies even in a noncommutative group. -/
theorem complete_square {G : Type*} [Group G] (a b c d q : G)
    (h : q = a * b * c⁻¹ * d⁻¹) : c = d⁻¹ * q⁻¹ * a * b := by
  subst q
  simp [mul_assoc]

/-- The mixed term from the four exponential series of the signed
increments (-X,-Y,X,Y). It is twice the commutator after cancellation
of all diagonal quadratic terms. -/
theorem corner_quadratic {A : Type*} [Ring A] (X Y : A) :
    (-X)*(-X) + (-Y)*(-Y) + X*X + Y*Y +
    2*((-X)*(-Y) + (-X)*X + (-X)*Y + (-Y)*X + (-Y)*Y + X*Y)
    = 2*(X*Y - Y*X) := by
  noncomm_ring

/-- The convex tangent sandwich after the affine Lipschitz bound.
Here d is the length of the gradient difference and r is the
distance of the evaluation point from the expansion point. -/
theorem tangent (d r e gap : ℝ) (he : 0 < e)
    (h : d^2 ≤ 18*e*gap) :
    d*r - gap ≤ 9*e*r^2/2 := by
  apply le_of_mul_le_mul_left _ he
  nlinarith only [h, sq_nonneg (d-9*e*r)]

/-- The common factor in the Hessian terms, with b²=mδ². -/
theorem corner_cost (m b d L : ℝ) (hb : b^2 = m*d^2) :
    (m*d^2 + d*L/m)*m^2 + b^2*m^2 = 2*m^3*d^2 + d*L*m := by
  by_cases hm : m=0
  · simp [hm]
  rw [hb]
  have h : d*L/m*m = d*L := div_mul_cancel₀ _ hm
  calc
    _ = 2*m^3*d^2 + (d*L/m*m)*m := by ring
    _ = _ := by rw [h]

#print axioms complete_square
#print axioms corner_quadratic
#print axioms tangent
#print axioms corner_cost

end CurvatureAverages
