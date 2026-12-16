import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite scalar steps in Joint densities of rectangular Wilson holonomies.
The Gaussian factorization and the conditional density arguments are
analytic proofs in the paper.
-/

namespace RectangleDensity

/-- Each mean path multiplicity is bounded by the largest edge probability. -/
theorem edge_energy (m : ℕ → ℝ) (b : ℝ)
    (h : ∀ i, 0 ≤ m i ∧ m i ≤ b) (n : ℕ) :
    (∑ i ∈ Finset.range n, (m i)^2) ≤
        ∑ i ∈ Finset.range n, b*m i := by
  apply Finset.sum_le_sum
  intro i _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h i).2 (h i).1

/-- The squared cost of a shifted two-offset average. -/
theorem exchange (S r w : ℝ) (hS : 0 ≤ S) (hr : 0 < r)
    (hw : w ≤ 2*r) :
    w*(S/r^2 + 4*r) ≤ 2*S/r + 8*r^2 := by
  calc
    _ ≤ (2*r)*(S/r^2 + 4*r) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by
      field_simp
      ring

/-- The scale constraint makes the straight part of the last average affordable. -/
theorem terminal (S l R : ℝ) (h : l ≤ S) (hS : 0 ≤ S)
    (hR : 0 < R) (hl : l ≤ 1024*R^2) :
    l*(1+S/R^2) ≤ 1025*S := by
  have h1 := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ S/R^2)
  have h2 : 1024*R^2*(S/R^2) = 1024*S := by
    field_simp
    ring
  linarith only [h,h1,h2]

/-- A common ratio of one half bounds the sum of the descending dyadic sizes. -/
theorem descending_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (1/2:ℝ)^i) + 2*(1/2:ℝ)^n = 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith only [ih]

/-- Distributing an endpoint displacement over each factor. -/
theorem product_derivative (S B x : ℝ) (hS : 0 < S) :
    S * (B * (x/S)^2) = B*x^2/S := by
  field_simp
  ring

/-- The second log derivative of a two-point mixture gets a nonnegative term. -/
theorem log_mixture (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*x+b*y)^2 ≤ (a+b)*(a*x^2+b*y^2) := by
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]

/-- The loss in the Gaussian exponent on a product neighborhood. -/
theorem ball_cost (x y r : ℝ) (hx : 0 ≤ x) (h : x ≤ y+r) :
    x^2/2 - r^2 ≤ y^2 := by
  have hh := mul_le_mul_of_nonneg_right h hx
  linarith only [hh,sq_nonneg (x-2*y),sq_nonneg (x-2*r)]

/-- The single-link contraction by the score covariance bound. -/
theorem score (c B z : ℝ) (hc : 0 ≤ c) (hB : 0 < B)
    (h : c*z ≤ B*(1-z)) :
    z ≤ B/(B+c) := by
  apply (le_div_iff₀ (by positivity : 0 < B+c)).mpr
  linarith only [h]

/-- A product bound with constants independent of the observed representation. -/
theorem product_lower (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1+(n:ℝ)*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (by positivity : (0:ℝ) ≤ 1+x)
    linarith only [h, show (0:ℝ) ≤ (n:ℝ)*x^2 by positivity]

/-- A lower bound for the trace defect from a squared contraction. -/
theorem casimir_defect (x z : ℝ) (hx : 0 ≤ x)
    (h : (1+x)*z^2 ≤ 1) :
    min 1 x / 4 ≤ 1-z := by
  have ha : min 1 x * (1+x) ≤ 2*x := by
    rcases le_total 1 x with h1 | h1
    · rw [min_eq_left h1]
      linarith only [h1]
    · rw [min_eq_right h1]
      nlinarith
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<1+x)
  linarith only [ha,h,mul_nonneg (by positivity : (0:ℝ)≤1+x) (sq_nonneg (1-z))]

/-- A dyadic witness threshold gives the retained exponential rate. -/
theorem witness (r m z B : ℝ) (hr : 0 < r)
    (h : m/r ≤ z*B) : m ≤ r*z*B := by
  have hh := (div_le_iff₀ hr).mp h
  linarith only [hh]

/-- Fixed minorization of each complete block yields iterated contraction. -/
theorem mixing (v : ℕ → ℝ) (d : ℝ) (hd : d ≤ 1)
    (h : ∀ n, v (n+1) ≤ (1-d)*v n) (n : ℕ) :
    v n ≤ (1-d)^n*v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hh := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hd)
    linarith only [h n,hh]

#print axioms edge_energy
#print axioms exchange
#print axioms terminal
#print axioms descending_sum
#print axioms product_derivative
#print axioms log_mixture
#print axioms ball_cost
#print axioms score
#print axioms product_lower
#print axioms casimir_defect
#print axioms witness
#print axioms mixing

end RectangleDensity
