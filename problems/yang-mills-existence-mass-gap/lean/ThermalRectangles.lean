import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite identities for "Uniform pressure estimates for two free fermion systems".
This file checks normalizations, moment cancellations, algebra in the spectral
projector formulas and shell exponents. It does not formalize the field limit.
-/

namespace ThermalRectangles

/-- Sums over lists (0,2,2,2) and (1,1,1,3) agree for every quadratic. -/
theorem list_cancellation (x y : ℝ) :
    x + 3*(x+2*y) = 3*(x+y) + (x+3*y) ∧
    x^2 + 3*(x+2*y)^2 = 3*(x+y)^2 + (x+3*y)^2 := by
  constructor <;> ring

/-- The maximum and mean per site of the independent energy representation. -/
theorem normalizations :
    ((96:ℝ)+42)/(77/6) ≤ 12 ∧
    ((32:ℝ)*(3/4)*(7/3)+21)/(77/6) = 6 := by
  exact ⟨by linarith, by ring⟩

/-- One determinant factor is a positive scalar times the shifted Laplacian. -/
theorem determinant_factor (r a l : ℝ) (hr : 0 < r) (ha : a < 1) :
    r*l+(1-r*l)*a = r*(1-a)*(l+a/(r*(1-a))) := by
  have h : 0 < 1-a := by linarith
  rw [mul_add, mul_div_cancel₀ _ (show r*(1-a) ≠ 0 by positivity)]
  ring

/-- Squaring the staggered symbol yields the lattice Laplacian coordinate. -/
theorem trig_pair (s c : ℝ) (h : s^2+c^2=1) :
    s^2+(1-c)^2 = 2-2*c := by
  linarith only [h]

/-- Normalization of the two spectral projections after using the
anticommutator relations for B and C. -/
theorem spectral_square (x ch sh : ℝ) (h : ch^2-sh^2=1)
    (hx : x = 2*(ch-1)) : x+(1-ch)^2=sh^2 := by
  linarith only [h,hx]

/-- Sign of the temporal sine coefficient at a positive time label. -/
theorem positive_time (a ch sh : ℝ) :
    (a*(ch+sh)-a*(ch-sh))/2 = a*sh ∧
    a-(a*(ch+sh)+a*(ch-sh))/2 = a*(1-ch) := by
  constructor <;> ring

/-- Difference between the zero-time coefficient and the symmetric
continuation, after multiplication by twice the hyperbolic sine. -/
theorem contact (ch sh : ℝ) :
    1-(ch-sh) - (1-ch) = sh := by
  ring

/-- Scale bound on an outer shell in four dimensions. -/
theorem shell (r h : ℝ) (hr : 0 < r) :
    (r*h)^4/r^6 = h^4/r^2 := by
  field_simp
  ring

/-- Stefan coefficients of all four blocks and of the sole light block. -/
theorem thermal_counts (c : ℝ) :
   64*((7:ℝ)/8*c/90) = 28*c/45 ∧
   16*((7:ℝ)/8*c/90) = 7*c/45 := by
  constructor <;> ring

#print axioms list_cancellation
#print axioms normalizations
#print axioms determinant_factor
#print axioms trig_pair
#print axioms spectral_square
#print axioms positive_time
#print axioms contact
#print axioms shell
#print axioms thermal_counts

end ThermalRectangles
