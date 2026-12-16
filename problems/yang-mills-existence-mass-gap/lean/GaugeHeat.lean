import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite implications in Heat flow on observed links and the Wilson thermal trace.
The calculations follow the geometric and conditional-law estimates of
the article. No compact group analysis or regulator limits are asserted.
-/

open scoped BigOperators

namespace GaugeHeat

/-- Scalar version of one component of the skew row-sum projection.
The residual has vanishing rows and columns, so it is orthogonal to
the potential difference. -/
theorem residual_orthogonality {ι : Type*} (s : Finset ι)
    (A : ι → ι → ℝ) (p : ι → ℝ)
    (hr : ∀ i, ∑ j ∈ s, A i j = 0)
    (hc : ∀ j, ∑ i ∈ s, A i j = 0) :
    ∑ i ∈ s, ∑ j ∈ s, (p i - p j) * A i j = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ s, ∑ j ∈ s, p i * A i j = 0 := by
    simp only [← Finset.mul_sum, hr, mul_zero, Finset.sum_const_zero]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, p j * A i j = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hc, mul_zero, Finset.sum_const_zero]
  rw [h1, h2, sub_zero]

/-- The skew part of a scalar pair of transposed blocks. -/
theorem skew_cost (a b : ℝ) : 2*((a-b)/2)^2 ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a+b)]

/-- Minimum energy bound at degree eight, after counting endpoints. -/
theorem gauge_gain (d ric hess : ℝ) (hd8 : d ≤ 8)
    (ht : 0 ≤ hess) (h : 4*ric ≤ d*hess) :
    ric/2 ≤ hess := by
  have h1 := mul_le_mul_of_nonneg_right hd8 ht
  linarith only [h, h1]

/-- A selected directional growth coefficient after the Ricci and
invariant Hessian contributions have been removed. -/
theorem growth (G H R V : ℝ) (hr : R/2 ≤ V)
    (h : G = 2*H-R-V) : G ≤ 2*H-3*R/2 := by
  linarith

/-- Affinity lower bound in the conditional variance argument. -/
theorem affinity (a e : ℝ) (h : 1-e/2 ≤ a) (he : e ≤ 1) :
    1-e ≤ a^2 := by
  have h0 : 0 ≤ 1-e/2 := by linarith
  have h1 : (1-e/2)^2 ≤ a^2 := by nlinarith
  nlinarith [sq_nonneg e]

/-- Multiplication of the three finite inequalities at the pressure step. -/
theorem pressure (F D L β A V C e : ℝ)
    (hF : 0 ≤ F) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (he : e ≤ 1)
    (hl : 2*F^2 ≤ V*(F+2*D))
    (hv : (1-e)*V ≤ C*A)
    (hc : L^2*C ≤ 16*β*D) :
    (1-e)*L^2*F^2 ≤ 8*β*A*D*(F+2*D) := by
  have h := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (1-e)*L^2 from mul_nonneg (sub_nonneg.mpr he) (sq_nonneg L))
  have j := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ L^2*(F+2*D) by positivity)
  have k := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ A*(F+2*D) by positivity)
  linarith only [h,j,k]

/-- Closed pressure comparison at coefficient one. -/
theorem contraction (F D : ℝ) (hn : 0 < F+D)
    (h : F^2 ≤ D*(F+2*D)) : F ≤ (2/3)*(F+D) := by
  by_contra! he
  have ht : 0 < F-2*D := by linarith
  nlinarith only [h, mul_pos ht hn]

/-- Subtraction of a finite center entropy incurs only a constant error. -/
theorem quotient (N M g r : ℝ) (h : N-g ≤ r*(M-g)) :
    N ≤ r*M+(1-r)*g := by
  linarith

theorem critical_cube : (2/3 : ℝ)<(7/8 : ℝ)^3 := by
  norm_num

/-- Convex decrements imply the winding lower bound at every lag. -/
theorem winding (a : ℕ → ℝ) (h₀ : 1 ≤ a 0) (b : ℝ)
    (h : ∀ n, a n - a (n+1) ≤ b) (n : ℕ) :
    1 - n*b ≤ a n := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih, h n]

/-- Variance retained after revealing both the orbit and the random pattern. -/
theorem erasure (x y p : ℝ) (hp : p ≤ 1) (hx : 0 ≤ x)
    (h : x ≤ y) : (1-p)*x^2 ≤ (1-p)*y^2 := by
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp)
  nlinarith

#print axioms residual_orthogonality
#print axioms skew_cost
#print axioms gauge_gain
#print axioms growth
#print axioms affinity
#print axioms pressure
#print axioms contraction
#print axioms quotient
#print axioms critical_cube
#print axioms winding
#print axioms erasure

end GaugeHeat
