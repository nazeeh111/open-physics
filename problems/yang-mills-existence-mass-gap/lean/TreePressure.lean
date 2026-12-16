import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected exact identities for "Thermal pressure from sparse observations
of open Wilson lines". The discrete group words and scalar eliminations
are formalized. The geometric and probabilistic arguments are separate. -/
namespace TreePressure

variable {G : Type*} [Group G]

/-- If F=a b c^{-1} d^{-1}, recover a crossing edge on either opposite side. -/
theorem recover_second (a b c d : G) :
    a⁻¹*(a*b*c⁻¹*d⁻¹)*d*c = b := by
  group

theorem recover_third (a b c d : G) :
    d⁻¹*(a*b*c⁻¹*d⁻¹)⁻¹*a*b = c := by
  group

/-- Internal propagation when both side edges are identity. -/
theorem tree_step (b d : G) : (1*b*1⁻¹*d⁻¹)*d = b := by
  group

/-- A fixed gauge at both roots preserves the observed product. -/
theorem root_path (a b c d g h i : G) :
    (a*g⁻¹)*(g*b*h⁻¹)*(h*c*i⁻¹)*(i*d) = a*b*c*d := by
  group

/-- The scalar endpoint estimate used before averaging a transverse line. -/
theorem trace_step (x y : ℝ) : x^2 ≤ 2*y^2 + 2*(x-y)^2 := by
  nlinarith [sq_nonneg (x-2*y)]

/-- The exact power balance for the tangential side contribution. -/
theorem side_cost (p j u : ℝ) :
    2*p^5*j*u ≤ p^10*j^2+u^2 := by
  nlinarith [sq_nonneg (p^5*j-u)]

/-- The coordinate derivative of the radial term costs part of the
positive kinetic form. -/
theorem radial_mixed (x y : ℝ) : x*y ≤ x^2/4 + y^2 := by
  nlinarith [sq_nonneg (x-2*y)]

theorem corner_absorb {energy loss j w : ℝ}
    (hp : energy ≥ 3*j/4 - loss)
    (hm : loss ≤ j/4 + w) : energy ≥ j/2 - w := by
  linarith

/-- Multiplying the reconstruction cost by b*t/q contributes exactly
the two terms paid by the anchor and curl estimates. -/
theorem reconstruction_scale (b t q a j : ℝ) :
    b*t*(q^3*a+q^5*j) = q*(b*t*q^2*a + b*t*q^4*j) := by
  ring

theorem reserve_mass {J A L H : ℝ}
    (h : H ≥ J/2+A-L) (hr : 2*L ≤ J/2+A) : L ≤ H := by
  linarith

theorem radius_exponent (p : ℝ) :
    (p^32)^2 * p^8 = (p^27)^2 * p^18 := by
  ring

theorem precision_density (p : ℝ) :
    p^12 = p^4*(p^2)^4 := by ring

/-- Ratio comparison after the two small parts are matched. -/
theorem parts {p q e bp bq : ℝ} (he : 0 ≤ e)
    (hp : 0 ≤ bp) (hq : 0 ≤ bq)
    (hlo : p-bp ≤ e*(q-bq))
    (hup : q-bq ≤ e*(p-bp)) : p ≤ e*q+bp ∧ q ≤ e*p+bq := by
  constructor
  · nlinarith [mul_nonneg he hq]
  · nlinarith [mul_nonneg he hp]

#print axioms recover_second
#print axioms recover_third
#print axioms tree_step
#print axioms root_path
#print axioms trace_step
#print axioms side_cost
#print axioms radial_mixed
#print axioms corner_absorb
#print axioms reconstruction_scale
#print axioms reserve_mass
#print axioms radius_exponent
#print axioms precision_density
#print axioms parts

end TreePressure
