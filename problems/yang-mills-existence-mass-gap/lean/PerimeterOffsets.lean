import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic parts of the adaptive boundary displacement and scale sum. -/
namespace PerimeterOffsets
open scoped BigOperators

section Path
variable {G : Type*} [Group G]

/-- The prefix h is computed from the original word. -/
def rotate (g : G) : G → List G → List G
  | _, [] => []
  | h, a :: l => (h⁻¹ * g * h * a) :: rotate g (h * a) l

/-- Recover the original prefix recursively before undoing the next letter. -/
def unrotate (g : G) : G → List G → List G
  | _, [] => []
  | h, b :: l =>
    let a := h⁻¹ * g⁻¹ * h * b
    a :: unrotate g (h * a) l

theorem rotate_prod (g h : G) (l : List G) :
    (rotate g h l).prod = h⁻¹ * g ^ l.length * h * l.prod := by
  induction l generalizing h with
  | nil => simp [rotate]
  | cons a l ih =>
    rw [rotate, List.prod_cons, ih, List.length_cons, List.prod_cons, pow_succ']
    group

theorem unrotate_rotate (g h : G) (l : List G) :
    unrotate g h (rotate g h l) = l := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    have hcancel : h⁻¹ * g⁻¹ * h * (h⁻¹ * g * h * a) = a := by group
    simp only [rotate, unrotate, hcancel, ih]

theorem rotate_unrotate (g h : G) (l : List G) :
    rotate g h (unrotate g h l) = l := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    have hcancel : h⁻¹ * g * h * (h⁻¹ * g⁻¹ * h * a) = a := by group
    simp only [unrotate, rotate, hcancel, ih]

theorem triangular_bijective (g h : G) : Function.Bijective (rotate g h) :=
  ⟨Function.LeftInverse.injective (unrotate_rotate g h),
   Function.RightInverse.surjective (rotate_unrotate g h)⟩

end Path

/-- An upper bound for the dyadic cross term after extracting the
    square roots of the two side lengths. -/
theorem scale_bound {ι : Type*} [Fintype ι] (x : ι → ℝ) (m : ι → ι → ℝ)
    (C : ℝ) (hm : ∀ i j, 0 ≤ m i j)
    (hr : ∀ i, ∑ j, m i j ≤ C)
    (hc : ∀ j, ∑ i, m i j ≤ C) :
    (∑ i, ∑ j, m i j * x i * x j) ≤ C * ∑ i, x i ^ 2 := by
  have he (i j : ι) : 2 * (m i j * x i * x j) ≤
      m i j * x i ^ 2 + m i j * x j ^ 2 := by
    nlinarith only [mul_nonneg (hm i j) (sq_nonneg (x i - x j))]
  have hrow : (∑ i, ∑ j, m i j * x i ^ 2) ≤ C * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hcol : (∑ i, ∑ j, m i j * x j ^ 2) ≤ C * ∑ j, x j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
  have hs : 2 * (∑ i, ∑ j, m i j * x i * x j) ≤
      (∑ i, ∑ j, m i j * x i ^ 2) + (∑ i, ∑ j, m i j * x j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => he i j
  linarith only [hs,hrow,hcol]

#print axioms rotate_prod
#print axioms unrotate_rotate
#print axioms rotate_unrotate
#print axioms triangular_bijective
#print axioms scale_bound
end PerimeterOffsets

