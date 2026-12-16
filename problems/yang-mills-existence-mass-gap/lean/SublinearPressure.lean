import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar steps from "Wilson pressure at sublinear observation
precision".  Geometry, probability, the differential inequalities before
reduction and the spectral and measure limits are not formalized here. -/
namespace SublinearPressure

/-- The lower bound for the square of the differential after a Taylor error. -/
theorem linearized_square (j err : ℝ) :
    j^2/2 - err^2 ≤ (j + err)^2 := by
  nlinarith [sq_nonneg (j + 2*err)]

/-- The mixed derivative of the nonnegative radial correction can be
absorbed at a cost of order the square of the coordinate radius. -/
theorem mixed_radial (j x A : ℝ) :
    -(A*x)^2/2 ≤ j^2/2-A*x*j := by
  nlinarith [sq_nonneg (j - A*x)]

/-- Once the positive part of the affine defect is paid for, the negative
curvature at a single face is of order r² in the scalar reduction. -/
theorem face_budget (j x y p : ℝ) (hp : y - 3*x^2 ≤ p) :
    -14*x^2 ≤ j^2/2 - 2*(x^2+y) + 2*p - 3*x*j := by
  nlinarith [sq_nonneg (j-3*x), sq_nonneg x]

theorem six_faces {s d : ℝ} (hc : 24*d ≤ s) :
    s/4 ≤ s/2 - 6*d := by linarith

/-- A nonzero activation requires a genuine residual. -/
theorem active_chord {r L F : ℝ} (high : 2*r^2 < L)
    (approximation : L ≤ F + r^2) : r^2 < F := by
  linarith

/-- Positive expansion on two copies, after summing their nonempty marks. -/
theorem combine_lifts (x y : ℝ) :
    (1+x)*(1+y)-1 = x+y+x*y := by ring

/-- The symmetric Hessian perturbation is quadratic in adjacent weights. -/
theorem symmetric_weight (x y u v : ℝ) :
    (x^2+y^2)*u*v - 2*(x*u)*(y*v) = (x-y)^2*u*v := by ring

theorem boundary_cost {m E w f : ℝ}
    (hw : 0 < w) (hlo : m/2*w^2 ≤ E)
    (hhi : E ≤ f*w) : m*w ≤ 2*f := by
  apply le_of_mul_le_mul_right _ hw
  nlinarith

/-- Fraction lost by discarding an event in one geometry only. -/
theorem one_sided {p P Q z : ℝ} (hP : 0 ≤ P) (hp : p ≤ 1/2)
    (h : (1-p)*P ≤ z*Q) : P ≤ 2*z*Q := by
  nlinarith [mul_le_mul_of_nonneg_right hp hP]

theorem central_count (k n components a b : ℝ) :
    (k*n+3*k)*a - 4*k*n*b - ((k*n+3*components)*a - 4*k*n*b) =
      3*(k-components)*a := by ring

theorem pressure_upper {w W k : ℝ} (h : W ≤ w) :
    (k-1)*w ≤ k*w-W := by linarith

/-- Fractional change of measure before applying Hölder. -/
theorem likelihood_cancellation {q z t r : ℝ} (hz : z ≠ 0) (ht : t ≠ 0) :
    z*(t/z)*(q/t)*r = q*r := by
  have h₁ : z*(t/z) = t := by rw [mul_comm, div_mul_cancel₀ _ hz]
  have h₂ : t*(q/t) = q := by rw [mul_comm, div_mul_cancel₀ _ ht]
  rw [h₁, h₂]

/-- Relative upper and lower estimates from nonnegative components. -/
theorem reduced_sandwich {p q d bad c : ℝ}
    (hbad : 0 ≤ bad) (hun : p ≤ c*(q-bad))
    (hup : q-bad ≤ c*(p+d)) (hc : 0 ≤ c) :
    p ≤ c*q ∧ q ≤ c*(p+d)+bad := by
  constructor
  · nlinarith [mul_nonneg hc hbad]
  · linarith

theorem symmetric_cross (k q p K L : ℝ) :
    (K-(k-1)*q^2) - (L-(k-1)*p^2) =
     K-L+(k-1)*(p-q)*(p+q) := by ring

/-- Positivity of the untwisted limiting sign expression before logs. -/
theorem chain_signs {a x b : ℝ} (ha : 0 ≤ a) (hx : a < 1)
    (hb : 1 < b) (hc : b < x) : a^2 < b ∧ b < x^2 := by
  constructor
  · nlinarith
  · nlinarith

#print axioms likelihood_cancellation
#print axioms reduced_sandwich
#print axioms symmetric_cross
#print axioms chain_signs
#print axioms linearized_square
#print axioms mixed_radial
#print axioms face_budget
#print axioms six_faces
#print axioms active_chord
#print axioms combine_lifts
#print axioms symmetric_weight
#print axioms boundary_cost
#print axioms one_sided
#print axioms central_count
#print axioms pressure_upper

end SublinearPressure
