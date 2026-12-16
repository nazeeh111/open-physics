import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite implications in "Thermal pressure at logarithmic cutoff tuning".
The transfer representation, analytic transforms and physical vacuum comparison
are mathematical inputs, outside this file.
-/

namespace ThermalTuning

/-- Four spatial/temporal increases bound the all-period error x, while
three spatial increases bound the finite-temperature error y.
The vacuum normalization error z is a suberror of x. -/
theorem pressure_difference (a c x y z : ℝ) (ha : 0 ≤ a)
    (ha4 : 4*a < 1) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hx : x ≤ 4*a*(c+x))
    (hy0 : 0 ≤ y) (hy : y ≤ 3*a*(c+x))
    (hz0 : 0 ≤ z) (hz : z ≤ x) :
    |y-z| ≤ 4*a*c/(1-4*a) := by
  have den : 0 < 1-4*a := sub_pos.mpr ha4
  have h1 : x ≤ 4*a*c/(1-4*a) := by
    apply (le_div_iff₀ den).mpr
    linarith only [hx]
  have h2 : 4*a*(c+x) ≤ 4*a*c/(1-4*a) := by
    apply (le_div_iff₀ den).mpr
    linarith only [mul_le_mul_of_nonneg_left hx ha]
  have h3 : y ≤ 4*a*(c+x) := by
    linarith only [hy, mul_nonneg ha (add_nonneg hc hx0)]
  exact abs_le.mpr ⟨by linarith only [h1, hz, hy0],
                      by linarith only [h2, h3, hz0]⟩

/-- Convert errors per lattice site to the dimensionless physical scale. -/
theorem physical_error (n h a c y z : ℝ) (ha : 0 ≤ a)
    (ha4 : 4*a < 1) (hc : 0 ≤ c)
    (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 4*a*(c*h^4+x))
    (hy0 : 0 ≤ y) (hy : y ≤ 3*a*(c*h^4+x))
    (hz0 : 0 ≤ z) (hz : z ≤ x) :
    |n^4*(y-z)| ≤ (n*h)^4*(4*a*c/(1-4*a)) := by
  have hp := pressure_difference a (c*h^4) x y z ha ha4
    (mul_nonneg hc (by positivity)) hx0 hx hy0 hy hz0 hz
  rw [abs_mul, abs_of_nonneg (show 0 ≤ n^4 by positivity)]
  calc
    _ ≤ n^4*(4*a*(c*h^4)/(1-4*a)) :=
       mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

/-- Subtracting the oriented integral recovers the lower endpoint. -/
theorem oriented_integral (n p q P Q : ℝ) :
    n^4*(P-Q) - n^4*((P-p)-(Q-q)) = n^4*(p-q) := by
  ring

/-- Any nonnegative profile monotone in time has these dyadic bounds. -/
theorem dyadic_bounds (t u A B C : ℝ) (ht : 0 ≤ t)
    (hlo : t ≤ u) (hhi : u ≤ 2*t)
    (hc : 0 ≤ C) (hb : C ≤ B) (ha : B ≤ A) :
    (2*t)^3*C ≤ 8*(u^3*B) ∧ u^3*B ≤ 8*(t^3*A) := by
  have h1 : t^3*C ≤ u^3*B := mul_le_mul
      (pow_le_pow_left₀ ht hlo 3) hb hc (by have := ht.trans hlo; positivity)
  have h2 : u^3*B ≤ (2*t)^3*A := mul_le_mul
      (pow_le_pow_left₀ (ht.trans hlo) hhi 3) ha (hc.trans hb) (by positivity)
  constructor
  · linarith only [h1]
  · linarith only [h2]

/-- A lower density bound conflicts with vanishing mean on one subsequence. -/
theorem density_obstruction (mean density threshold : ℝ)
    (ht : 0 < threshold) (hd : 1/2 ≤ density)
    (hl : threshold*density ≤ 8*mean) :
    0 < mean := by
  have h : 0 < density := by linarith
  linarith only [hl, mul_pos ht h]

/-- Completing the tilted Gaussian square in the nonzero momentum test. -/
theorem heat_square (u t p : ℝ) (hu : 0 < u) :
    -(u^2)*t^2 - p^2/(4*u^2) + p*t = -(t*u-p/(2*u))^2 := by
  field_simp
  ring

/-- The cosh kernel changes the exponent exactly by the radial parameter. -/
theorem radial_exponent (u p v a : ℝ) (he : v^2=p^2-4*a) :
    -(p^2)/(4*u)+v^2/(4*u) = -a/u := by
  rw [he]
  ring

/-- Row-factor Vandermonde determinant for the mass-list matching step. -/
theorem moment_jacobian (a b c : ℝ) :
    (2*a)*(3*b^2*4*c^3-3*c^2*4*b^3)
    -(2*b)*(3*a^2*4*c^3-3*c^2*4*a^3)
    +(2*c)*(3*a^2*4*b^3-3*b^2*4*a^3)
    = 24*a*b*c*(b-a)*(c-a)*(c-b) := by
  ring

/-- Sharp log powers at the signed and absolute weak-coupling endpoints. -/
theorem endpoint_exponents :
    (6:ℝ)-7 ≤ -1/5 ∧ 4-(3:ℝ)/5*7 = -1/5 ∧
    ((5:ℝ)-3/5*9)/2 = -1/5 ∧
    (4:ℝ)-4/5-(3/10)*(32/3)=0 := by
  refine ⟨by linarith, by ring, by ring, by ring⟩

/-- Exact coefficient cancellation in the sixteen-species example. -/
theorem explicit_list (u : ℝ) :
    u^2+10*(u+2)^2+5*(u+4)^2 = 5*(u+1)^2+10*(u+3)^2+(u+5)^2 ∧
    u^3+10*(u+2)^3+5*(u+4)^3 = 5*(u+1)^3+10*(u+3)^3+(u+5)^3 ∧
    u^4+10*(u+2)^4+5*(u+4)^4 = 5*(u+1)^4+10*(u+3)^4+(u+5)^4 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Scale a bound at rounded time x back to time t without a mesh-ratio
loss in the additive error. -/
theorem round_weight (x t U f g C : ℝ) (hx : 0 < x) (ht : x ≤ t)
    (hc : 0 ≤ C) (hfg : f ≤ g) (h : x^3*g ≤ U + C*x^4) :
    t^3*f ≤ (t/x)^3*U + C*t^4 := by
  have hu : 0 ≤ t := hx.le.trans ht
  have lower : t^3*f ≤ t^3*g := mul_le_mul_of_nonneg_left hfg (by positivity)
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ (t/x)^3 by positivity)
  have h2 : (t/x)^3*(x^3*g) = t^3*g := by
    field_simp
    ring
  have h3 : (t/x)^3*(U+C*x^4) = (t/x)^3*U + C*t^3*x := by
    field_simp
    ring
  rw [h2, h3] at h1
  linarith only [lower, h1, mul_le_mul_of_nonneg_left ht
    (show 0 ≤ C*t^3 by positivity)]

#print axioms explicit_list
#print axioms round_weight
#print axioms pressure_difference
#print axioms physical_error
#print axioms oriented_integral
#print axioms dyadic_bounds
#print axioms density_obstruction
#print axioms heat_square
#print axioms radial_exponent
#print axioms moment_jacobian
#print axioms endpoint_exponents

end ThermalTuning
