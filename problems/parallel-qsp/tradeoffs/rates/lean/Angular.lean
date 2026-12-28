import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular tests for pairing

The variables in the first three results denote logarithmic costs, scores
or values of the two test functions. They check finite algebra given the
bounds on individual terms. No analytic test, numerical cover or matching
duality is assumed to follow from these results.
-/

namespace AngularTest

open Finset

/-- The two-site mixture has masses b and a before normalization. We keep
b-a units of the first site and use a units of each site in cross pairs.
The logarithmic numerator is bounded by the average of G plus c. -/
theorem two_site {a b t c D M g h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (he : D - g - c ≤ t * a)
    (hc : M - D + t * b ≤ h + c) :
    (b-a) * D + a * M ≤ b * g + a * h + (a+b) * c := by
  linarith only [mul_le_mul_of_nonneg_left he (ha.trans hab),
    mul_le_mul_of_nonneg_left hc ha]

/-- The same test holds for any pair of log prices x,y subject to the
individual and pair constraints of the assignment dual. -/
theorem dual_pair {a b t c D M g h x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (he : D - g - c ≤ t * a) (hc : M - D + t * b ≤ h + c)
    (hx : x ≤ D) (hm : x + y ≤ M) :
    b * (x - g - c) + a * (y - h - c) ≤ 0 := by
  linarith only [two_site ha hab he hc, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left hm ha]

/-- On all positive and all reflected negative sites, sum the pairwise
price inequalities. Zero-weight sites may occur on either side. -/
theorem price_sum {n m : ℕ} {a x : Fin n → ℝ} {b y : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hx : ∀ i, x i ≤ a i) (hy : ∀ j, y j ≤ b j)
    (hp : ∀ i j, b j * x i + a i * y j ≤ 0) :
    ∑ i, x i + ∑ j, y j ≤ |(∑ i, a i) - ∑ j, b j| := by
  have hA : 0 ≤ ∑ i, a i := sum_nonneg (fun i _ => ha i)
  have hB : 0 ≤ ∑ j, b j := sum_nonneg (fun j _ => hb j)
  have hX : ∑ i, x i ≤ ∑ i, a i := sum_le_sum (fun i _ => hx i)
  have hY : ∑ j, y j ≤ ∑ j, b j := sum_le_sum (fun j _ => hy j)
  have hC : (∑ j, b j) * (∑ i, x i) + (∑ i, a i) * (∑ j, y j) ≤ 0 := by
    have t : ∑ i, ∑ j, (b j * x i + a i * y j) ≤ 0 :=
      sum_nonpos (fun i _ => sum_nonpos (fun j _ => hp i j))
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum] at t
    exact t
  rcases le_total (∑ j, b j) (∑ i, a i) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases hA.eq_or_lt with z | pos
    · linarith
    apply le_of_mul_le_mul_left _ pos
    linarith only [hC, mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases hB.eq_or_lt with z | pos
    · linarith
    apply le_of_mul_le_mul_left _ pos
    linarith only [hC, mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr h)]

/-- Algebraic identity for the convexity reduction. The coordinates of w
are p and b, with d giving the radial displacement. -/
theorem modulus_square (p b d x : ℝ) (hb : b^2 = (1-p^2)*(1-d)) :
    ((1+p^2-b^2)/2-p*x)^2 + (b*(p-x))^2 =
      (p-x+d*(1-p^2)*x/2)^2 + (d*(1-p^2))^2*(1-x^2)/4 := by
  rw [mul_pow, hb]
  ring

/-- Cleared form of the quadratic maximum in the branch p > 0. -/
theorem vertex (p u x r : ℝ) :
    4*p*((u-p*x)*(x+r)) ≤ (u+p*r)^2 := by
  linarith only [sq_nonneg (2*p*x-u+p*r)]

#print axioms two_site
#print axioms dual_pair
#print axioms price_sum
#print axioms modulus_square
#print axioms vertex

end AngularTest
