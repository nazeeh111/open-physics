import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite algebraic steps in "Temporal response of the energy density
and the vacuum mass threshold". The local translation estimate,
propagator comparison, derivatives and limits are analytic inputs
in the manuscript.
-/
noncomputable section
namespace OneColumn

/-- Comparison of the two spin-two projector weights at fixed mass. -/
theorem spin_two {k σ E : ℝ} (hs : 0 < σ) (h : σ ≤ E^2) :
    k^4/σ ≤ 3/2 * E^2 * (2*k^4/(3*σ^2)) := by
  calc
    _ = k^4*σ/σ^2 := by field_simp; ring
    _ ≤ k^4*E^2/σ^2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (by positivity)) (sq_nonneg _)
    _ = _ := by ring

/-- Geometric-series numerator after the lattice frequency substitution. -/
theorem geometric (r z d : ℝ) :
    d*(1-r^2) - d*(1-2*r*z+r^2) = 2*d*(r*z-r^2) := by ring

/-- Fourth-order Taylor subtraction for one Stieltjes denominator. -/
theorem resolvent_remainder {D x : ℝ} (hD : 0 < D) (hx : 0 ≤ x) :
    1/(D+x) - (1/D - x/D^2 + x^2/D^3 - x^3/D^4) =
      x^4/(D^4*(D+x)) := by
  have hp : 0 < D+x := by positivity
  field_simp
  ring

/-- An elementary divided difference adds one resolvent and reverses sign. -/
theorem difference_step {D x y z : ℝ} (hx : 0 < D+x) (hy : 0 < D+y)
    (hd : x ≠ y) :
    ((z/(D+x)) - (z/(D+y)))/(x-y) = -z/((D+x)*(D+y)) := by
  have hn := sub_ne_zero.mpr hd
  field_simp
  ring

def cubic (a b c d x : ℝ) : ℝ := a+b*x+c*x^2+d*x^3

/-- Integer multiples of the limiting divided-difference coefficients
annihilate cubics on the five squared frequencies. -/
theorem cubic_cancel (a b c d t : ℝ) :
    42*cubic a b c d t - 96*cubic a b c d (4*t) +
      81*cubic a b c d (9*t) - 32*cubic a b c d (16*t) +
      5*cubic a b c d (25*t) = 0 := by
  unfold cubic
  ring

/-- The two opposite trace gaps preserve the correct total length. -/
theorem long_powers (N u v x : ℝ) :
    (N-2*u-x)+(N-2*v-x) = 2*(N-u-v-x) := by ring

/-- Forward powers are convex even at the edge of a zero eigenspace. -/
theorem heat_convex {a b w : ℝ} (hw : 0 ≤ w) :
    0 ≤ w*(a^2+b^2-2*a*b) := by
  rw [show a^2+b^2-2*a*b = (a-b)^2 by ring]
  exact mul_nonneg hw (sq_nonneg _)

/-- The finite observation weight produces a second nonnegative term. -/
theorem triangular_identity (x y z t d : ℝ) :
    (t+d)*x+(t-d)*z-2*t*y = t*(x+z-2*y)+d*(x-z) := by ring

theorem triangular_nonneg {x y z t d : ℝ}
    (hc : 2*y ≤ x+z) (hm : z ≤ x) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    0 ≤ (t+d)*x+(t-d)*z-2*t*y := by
  rw [triangular_identity]
  exact add_nonneg (mul_nonneg ht (sub_nonneg.mpr hc))
    (mul_nonneg hd (sub_nonneg.mpr hm))

/-- One common remote-word weight gives at least the smallest response. -/
theorem marker_min {ι : Type*} (s : Finset ι) (u f : ι → ℝ) {m : ℝ}
    (h : ∀ i ∈ s, m ≤ f i) (hp : 0 < ∑ i ∈ s, (u i)^2) :
    m ≤ (∑ i ∈ s, (u i)^2*f i)/(∑ i ∈ s, (u i)^2) := by
  apply (le_div_iff₀ hp).mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)

/-- A strict bound on the response contradicts the low-mass alternative. -/
theorem threshold {a m D c : ℝ}
    (alternative : m < a → c ≤ a*D) (h : a*D < c) : a ≤ m := by
  exact le_of_not_gt fun hm => (not_le.mpr h) (alternative hm)

#print axioms spin_two
#print axioms geometric
#print axioms resolvent_remainder
#print axioms difference_step
#print axioms cubic_cancel
#print axioms long_powers
#print axioms heat_convex
#print axioms triangular_identity
#print axioms triangular_nonneg
#print axioms marker_min
#print axioms threshold

end OneColumn
