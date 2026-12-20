import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar comparisons for Transverse averages and bounded spacelike
transfers of a translation current. The analytic continuation,
physical identification and Wilson rate remain outside this file.
-/

noncomputable section
namespace BoundedTransfers

/-- Squared complex tube identity before division by the sum. -/
theorem tube_square (x y b : ℝ) :
    (x^2 + y^2 + b^2)^2 - ((x^2 - y^2 + b^2)^2 + (2*x*y)^2) =
         4*b^2*y^2 := by
  ring

/-- The positive square deficit keeps both shell branches inside their tube. -/
theorem depth {y v b R : ℝ} (hy : 0 < y) (hv : 0 ≤ v) (hb : 0 < b)
    (hR : 0 < R) (hs : b^2*y^2 ≤ R*(y^2-v^2)) :
    b^2*y/(2*R) ≤ y-v := by
  have hvy : v < y := by
    by_contra! e
    have hnon : y^2 - v^2 ≤ 0 := by nlinarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos hR.le hnon
    exact (not_lt_of_ge (hs.trans hprod)) (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 2*R)).mpr
  apply le_of_mul_le_mul_right _ hy
  nlinarith only [hs, mul_nonneg hR.le (sq_nonneg (y-v))]

/-- One transverse component recovered by contracting the spatial curl. -/
theorem transverse {x y z : ℝ} (u v w : ℝ)
    (hn : x^2 + y^2 + z^2 = 1) :
    y*(y*u-x*v) + z*(z*u-x*w) = u-x*(x*u+y*v+z*w) := by
  linear_combination u * hn

/-- Exact mass-denominator comparison for the filtered vacuum norm. -/
theorem denominator {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    1/(s*(s+b^2)^2) ≤ 1/(4*b^2*s^2) := by
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [mul_nonneg hs.le (sq_nonneg (s-b^2))]

/-- At fixed positive energies below the light cone, rationalizing the
time resolvent keeps the spacelike length in the denominator. -/
theorem resolvent {e t p b s : ℝ} (he : 0 < e) (ht : 0 < t)
    (he2 : e^2 = p^2+s) (ht2 : p^2 = t^2+b^2) :
    e-t = (s+b^2)/(e+t) := by
  apply (eq_div_iff (by positivity : e+t ≠ 0)).mpr
  nlinarith

/-- Algebra of the odd difference at the two imaginary rest points. -/
theorem branch_charge {B : ℝ} (hB : 0 < B) (Q : ℝ) :
    (2/3)*(Q/B) - (2/3)*(-Q/B) = 4*Q/(3*B) := by
  field_simp
  ring

/-- A near-maximizing scale absorbs the whole larger-energy envelope. -/
theorem envelope {N : ℕ} {x y a b w : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hnear : w/2 ≤ a/x^N) (hfar : b/(x*y)^N ≤ w) :
    b ≤ 2*y^N*a := by
  rw [mul_pow] at hfar
  have h1 := (div_le_iff₀ (by positivity : 0 < x^N*y^N)).mp hfar
  have h2 := (le_div_iff₀ (by positivity : 0 < x^N)).mp hnear
  nlinarith only [h1, mul_le_mul_of_nonneg_right h2 (pow_nonneg hy.le N)]

/-- This positivity is the power margin used in the small-shell test. -/
theorem exponent {g η θ ε : ℝ} (hg : g = 1 - θ/2)
    (he : ε*(1-η) < 2*(g-η)) :
    θ < (1-η)*(2-ε) := by
  nlinarith

/-- The midpoint exponent balances the two possible boost losses. -/
theorem balanced (g : ℝ) :
    g + (1+g)/2 - 1 = (3*g-1)/2 ∧
    2*g - (1+g)/2 = (3*g-1)/2 := by
  constructor <;> ring

#print axioms tube_square
#print axioms depth
#print axioms transverse
#print axioms denominator
#print axioms resolvent
#print axioms branch_charge
#print axioms envelope
#print axioms exponent
#print axioms balanced
end BoundedTransfers
