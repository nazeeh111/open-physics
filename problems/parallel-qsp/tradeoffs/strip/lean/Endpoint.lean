import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite inequalities in the vertical strip arguments

All bounds here use real scalar multiplication with denominators cleared.
They cover the middle block in the scalar upper bound, the endpoint gap,
the cancellation by an exchange, and the central remainder.
-/

namespace VerticalStrip

/-- Reversing loads preserves the larger of the old and new ranges. -/
theorem paired_range {x y u v a b : ℝ} (hxy : x ≤ y) (huv : v ≤ u)
    (ha : y - x ≤ a) (hb : u - v ≤ b) :
    -(max a b) ≤ (x + u) - (y + v) ∧ (x + u) - (y + v) ≤ max a b := by
  constructor
  · linarith [le_max_left a b]
  · linarith [le_max_right a b]

/-- Third piece of the mirrored two-gap vector when it increases with t.
Here u is k-v, w is v-r and m is half the list length. -/
theorem middle_increasing {r u w t m : ℝ} (hr : 0 ≤ r)
    (hu : r ≤ u) (hm : w ≤ m) (ht : t * (m+w) ≤ m) :
    (t * u + (1 - t) * r) * (m+w) ≤ (u+r)*m := by
  linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hm hr]

/-- Third piece of the mirrored two-gap vector when it decreases with t. -/
theorem middle_decreasing {r u w t m : ℝ} (hu : 0 ≤ u)
    (hr : u ≤ r) (hw : 0 ≤ w) (hm : w ≤ m) (ht : r ≤ t * (m+r)) :
    w * (t * u + (1 - t) * r) * (m+r) ≤ r * (u+w) * m := by
  have h := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hr)
  linarith only [mul_le_mul_of_nonneg_left h hw,
    mul_le_mul_of_nonneg_left hm (mul_nonneg (hu.trans hr) hu)]

/-- Loss deficit if a selected prefix misses the prescribed subset. -/
theorem middle_odd {n k p d g : ℝ} (hg : 2*n ≤ (n+1)*g)
    (hn : p*(k-p) ≤ n*d) (hd : 0 ≤ d) :
    (n+1)*(2*p*(k-p) - g*d) ≤ 2*n*p*(k-p) := by
  linarith only [hn, mul_le_mul_of_nonneg_right hg hd]

/-- At the right end the gap between squared distances does not use
the imaginary part of the site. -/
theorem outward {x a b : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 1)
    (ha : a ≤ 18/25) :
    (1 - x) * (3/50) ≤ ((1-a)^2 + b^2) - ((x-a)^2 + b^2) := by
  have h : 3/50 ≤ 1+x-2*a := by linarith
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx')]

/-- Moving the two endpoint discrepancies to their mean. -/
theorem endpoint_exchange (x y : ℝ) :
    max (x + (y-x)/2) (y - (y-x)/2) = (x+y)/2 := by
  rw [show x + (y-x)/2 = (x+y)/2 by ring, show y - (y-x)/2 = (x+y)/2 by ring]
  exact max_self _

/-- The central linear error is absorbed by the quadratic loss. -/
theorem central (u v a : ℝ) :
    4*a*(u*v - a*v^2) ≤ u^2 := by
  linarith only [sq_nonneg (u-2*a*v)]

#print axioms paired_range
#print axioms middle_increasing
#print axioms middle_decreasing
#print axioms middle_odd
#print axioms outward
#print axioms endpoint_exchange
#print axioms central

end VerticalStrip
