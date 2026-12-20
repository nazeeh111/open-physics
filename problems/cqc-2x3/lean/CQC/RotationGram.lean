import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Soundness of the residual and interval-factor tests for a list of
Gram blocks. Coordinates are real, or the two components of a complex
coefficient column. No fixed matrix size is needed. -/

noncomputable section
namespace CQC.Rotation
open Finset

variable {ι : Type} [Fintype ι]

def quadratic (g : ι → ι → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, g i j * v i * v j

def projected (l : ι → ι → ℝ) (i j : ι) : ℝ := ∑ k, l i k * l j k

theorem factor_identity (l : ι → ι → ℝ) (v : ι → ℝ) :
    quadratic (projected l) v = ∑ k, (∑ i, l i k * v i)^2 := by
  unfold quadratic projected
  calc
    _ = ∑ i, ∑ j, ∑ k, (l i k * v i) * (l j k * v j) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [sum_mul, sum_mul]
      apply sum_congr rfl
      intros
      ring
    _ = ∑ i, ∑ k, ∑ j, (l i k * v i) * (l j k * v j) := by
      apply sum_congr rfl
      intros
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]

theorem residual_pair (a x y : ℝ) :
    -( |a| * x^2 + |a| * y^2 ) ≤ 2*(a*x*y) := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    linarith [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_nonpos h]
    linarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x-y))]

theorem residual_sign (r : ι → ι → ℝ) (d v : ι → ℝ)
    (symm : ∀ i j, r i j = r j i)
    (diag : ∀ i, (∑ j, |r i j|) ≤ d i) :
    0 ≤ quadratic r v + ∑ i, d i * v i^2 := by
  have h : -(∑ i, ∑ j, (|r i j| * v i^2 + |r i j| * v j^2)) ≤
      2 * quadratic r v := by
    unfold quadratic
    rw [← sum_neg_distrib, mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_neg_distrib, mul_sum]
    exact sum_le_sum (fun j _ => residual_pair _ _ _)
  have h1 : (∑ i, ∑ j, |r i j| * v i^2) ≤ ∑ i, d i * v i^2 := by
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (diag i) (sq_nonneg _)
  have h2 : (∑ i, ∑ j, |r i j| * v j^2) = ∑ i, ∑ j, |r i j| * v i^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [symm i j]
  simp only [sum_add_distrib] at h
  linarith

theorem gram_sign {g l r : ι → ι → ℝ} {d : ι → ℝ} {scale : ℝ}
    (sc : 0 < scale)
    (symm : ∀ i j, r i j = r j i)
    (diag : ∀ i, (∑ j, |r i j|) ≤ d i)
    (decomp : ∀ v, scale * quadratic g v =
      quadratic (projected l) v + quadratic r v + ∑ i, d i * v i^2)
    (v : ι → ℝ) : 0 ≤ quadratic g v := by
  have h := residual_sign r d v symm diag
  apply nonneg_of_mul_nonneg_right _ sc
  rw [decomp, factor_identity, add_assoc]
  exact add_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) h

theorem interval_weight {a b z c : ℝ} (hc : 0 ≤ c) (hl : a ≤ z) (hu : z ≤ b) :
    0 ≤ c * (z-a) * (b-z) :=
  mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)

theorem certificate_sign {n P multiplier center : ℝ}
    (d : ι → ℕ) (g : ∀ i, Fin (d i) → Fin (d i) → ℝ)
    (v w : ∀ i, Fin (d i) → ℝ) (weight : ι → ℝ)
    (hn : 0 < n) (hc : center = 0)
    (hw : ∀ i, 0 ≤ weight i)
    (hg : ∀ i u, 0 ≤ quadratic (g i) u)
    (cert : n * P = multiplier * center +
      ∑ i, weight i * (quadratic (g i) (v i) + quadratic (g i) (w i))) :
    0 ≤ P := by
  apply nonneg_of_mul_nonneg_right _ hn
  rw [cert, hc, mul_zero, zero_add]
  exact sum_nonneg (fun i _ => mul_nonneg (hw i) (add_nonneg (hg i _) (hg i _)))

end CQC.Rotation
