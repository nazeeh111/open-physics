import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic parts of the retained-slab criterion.  The information ledger
uses a function of finite collections of variables, representing entropy
when it is finite.  The conditional information bounds, projection
inequalities and analytic limits are hypotheses, not formalized facts
about the Wilson measure.
-/

open scoped BigOperators

namespace RetainedBridges

variable {ι : Type*}

/-- Conditional information expressed as an entropy difference. -/
def information (H : Set ι → ℝ) (X Y J : Set ι) : ℝ :=
  H (X ∪ J) + H (Y ∪ J) - H J - H (X ∪ Y ∪ J)

/-- The two-sided history chain rule, including fixed separators. -/
theorem history_step (H : Set ι → ℝ) (A B U V J : Set ι) :
    information H (A ∪ U) (B ∪ V) J =
      information H A B J + information H U (B ∪ V) (A ∪ J)
        + information H A V (B ∪ J) := by
  unfold information
  simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]
  ring

theorem history_bound (H : Set ι → ℝ) (A B U V J : Set ι)
    (a b e : ℝ) (h : information H A B J ≤ e)
    (h₁ : information H U (B ∪ V) (A ∪ J) ≤ a)
    (h₂ : information H A V (B ∪ J) ≤ b) :
    information H (A ∪ U) (B ∪ V) J ≤ e + a + b := by
  rw [history_step]
  exact add_le_add (add_le_add h h₁) h₂

theorem history_sum (f e : ℕ → ℝ) (h : ∀ j, f (j+1) ≤ f j + 2*e j) (n : ℕ) :
    f n ≤ f 0 + 2 * ∑ j ∈ Finset.range n, e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [h n]

/-- Conditioning on additional nearby records and retaining a target
costs at most the whole conditional information, under nonnegativity. -/
theorem expose_nearby (H : Set ι → ℝ) (A B U J : Set ι)
    (h : 0 ≤ information H A B J) :
    information H U B (A ∪ J) ≤ information H (A ∪ U) B J := by
  have e : information H (A ∪ U) B J =
      information H A B J + information H U B (A ∪ J) := by
    unfold information
    simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]
    ring
  linarith

/-- Logarithmic power margin for the tabulation cost. -/
theorem record_margin (e : ℝ) (he : 0 < e) :
    2 < 2+e/8 ∧ 4*(2+e/8)+1 < 9+e := by
  constructor <;> linarith

/-- The factor three in the sequence of spacings beats the factor
two used to divide each fixed physical margin. -/
theorem distance_growth (a b w : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hw : 0 ≤ w) (h : 3*b ≤ a) :
    (3/2)*(w/a) ≤ (w/2)/b := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ ha hb).mpr
  nlinarith [mul_le_mul_of_nonneg_left h hw]

/-- Clipping controls the squared size of the second projection. -/
theorem clipped_square (a b c D : ℝ) (h : b^2 ≤ c*a*b + D) :
    b^2 ≤ c^2*a^2 + 2*D := by
  nlinarith [sq_nonneg (b-c*a)]

/-- Project away the first vector.  This version also covers the
zero-norm case after multiplying through by a squared norm. -/
theorem projection_product (a b c D : ℝ) (hb : b^2 ≤ a^2)
    (hD : 0 ≤ D) (h : b^2 ≤ c*a*b + D) :
    b^2*(a^2-b^2) ≤ a^2*(c^2*(a^2-b^2)+2*D) := by
  have h₁ := mul_le_mul_of_nonneg_right (clipped_square a b c D h)
    (sub_nonneg.mpr hb)
  nlinarith [mul_nonneg hD (sq_nonneg b)]

theorem projection_division (a b c D : ℝ) (ha : 0 < a)
    (hb : b^2 ≤ a^2) (hD : 0 ≤ D) (h : b^2 ≤ c*a*b + D) :
    b^2 - b^4/a^2 ≤ c^2*(a^2-b^2)+2*D := by
  rw [sub_le_comm]
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  nlinarith [projection_product a b c D hb hD h]

/-- The additive error works at c = 0 as well. -/
theorem update_bound (q a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : q^2 ≤ q*a + d^2) : q ≤ a + d := by
  by_contra! hq
  nlinarith [mul_pos (show 0 < q-d by linarith)
    (show 0 < q-a-d by linarith), mul_nonneg ha hd]

theorem gradient_forcing (q a b c D M : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (h : q^2 ≤ q*(a+c*b)+(M*D)^2) :
    q ≤ a + c*b + M*D := by
  exact update_bound q (a+c*b) (M*D)
    (add_nonneg ha (mul_nonneg hc hb)) (mul_nonneg hM hD) h

/-- Integrating the heat equation with the nearest-neighbor gradient
bound gives a strictly dissipative sum for c < 1/2. -/
theorem contraction_slack (c : ℝ) (hc : c < 1/2) : 0 < 1-2*c := by
  linarith

theorem residual_bound (x a c t : ℝ) (hc : c < 1/2)
    (h : x ≤ 2*c*x+a+t) : x ≤ (a+t)/(1-2*c) := by
  apply (le_div_iff₀ (contraction_slack c hc)).mpr
  nlinarith

/-- Ratio of the spatial Green function. -/
theorem positive_ratio (q : ℝ) (hq : 0 < q) (h : q < 1) :
    0 < q/(1+q^2) ∧ q/(1+q^2) < 1/2 := by
  refine ⟨by positivity, ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < 1+q^2)).mpr
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

theorem green_peak (q : ℝ) (hq : 0 < q) (h : q < 1) :
    (1+q^2)/(1-q^2) - 2*(q/(1+q^2))*((1+q^2)/(1-q^2)*q) = 1 := by
  have h₀ : 0 < 1-q^2 := by nlinarith
  have h₁ : 0 < 1+q^2 := by positivity
  field_simp
  ring

theorem green_step (d q : ℝ) (n : ℕ) :
    d*q^(n+1) - q/(1+q^2) * (d*q^n+d*q^(n+2)) = 0 := by
  have h₁ : 0 < 1+q^2 := by positivity
  rw [sub_eq_zero, div_mul_eq_mul_div, (eq_div_iff h₁.ne'), pow_add q n 1, pow_add q n 2]
  ring

theorem green_comparison (x a b c : ℝ) (hc : 0 ≤ c) (hu : c < 1/2)
    (ha : a ≤ x) (hb : b ≤ x) (h : x ≤ c*(a+b)) : x ≤ 0 := by
  by_contra! hx
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) hc,
    mul_pos (contraction_slack c hu) hx]

/-- Scalar polynomial filter at one transfer eigenvalue. -/
theorem threshold_kernel (q z : ℝ) (i j : ℕ) :
    q*(z^(i+j)-z^(i+j+1)) - (z^(i+j+1)-z^(i+j+2))
      = z^i*z^j*(1-z)*(q-z) := by
  simp only [pow_succ, pow_add]
  ring

theorem filter_nonnegative (q z p : ℝ) (hz : z ≤ q ∨ z = 1) (hq : q < 1) :
    0 ≤ p^2 * (1-z) * (q-z) := by
  rcases hz with hz | hz
  · exact mul_nonneg (mul_nonneg (sq_nonneg p) (sub_nonneg.mpr (by linarith)))
      (sub_nonneg.mpr hz)
  · simp [hz]

theorem filter_detects (q z p : ℝ) (h : q < z) (hz : z < 1) (hp : p ≠ 0) :
    p^2 * (1-z) * (q-z) < 0 := by
  exact mul_neg_of_pos_of_neg
    (mul_pos (sq_pos_of_ne_zero hp) (sub_pos.mpr hz)) (sub_neg.mpr h)

end RetainedBridges

#print axioms RetainedBridges.history_step
#print axioms RetainedBridges.history_bound
#print axioms RetainedBridges.history_sum
#print axioms RetainedBridges.expose_nearby
#print axioms RetainedBridges.record_margin
#print axioms RetainedBridges.distance_growth
#print axioms RetainedBridges.clipped_square
#print axioms RetainedBridges.projection_product
#print axioms RetainedBridges.projection_division
#print axioms RetainedBridges.update_bound
#print axioms RetainedBridges.gradient_forcing
#print axioms RetainedBridges.contraction_slack
#print axioms RetainedBridges.residual_bound
#print axioms RetainedBridges.positive_ratio
#print axioms RetainedBridges.green_peak
#print axioms RetainedBridges.green_step
#print axioms RetainedBridges.green_comparison
#print axioms RetainedBridges.threshold_kernel
#print axioms RetainedBridges.filter_nonnegative
#print axioms RetainedBridges.filter_detects
