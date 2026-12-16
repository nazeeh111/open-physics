import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! The implication from three averaged norms of alternating tensors to
the pair identities. The input norms are for ordered pairs, with zero
on the diagonal. Complex vector spaces are viewed as real inner product
spaces. The three-copy calculation of these averages is separate. -/

namespace Q733.Cubic

noncomputable section
open Finset
open scoped InnerProductSpace
set_option maxHeartbeats 700000

abbrev Site := Fin 7
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (W : Site → Site → E)

def row (i : Site) : E := ∑ j, W i j
def vertex (i : Site) : E := (1/5 : ℝ) • row W i

theorem centered (hs : ∑ i, row W i = 0) : ∑ i, vertex W i = 0 := by
  simp only [vertex, ← Finset.smul_sum, hs, smul_zero]

theorem vertex_energy (he : ∑ i, ‖row W i‖^2 = 45) :
    ∑ i, ‖vertex W i‖^2 = 9/5 := by
  simp only [vertex, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum, he]
  norm_num

lemma row_factor (i : Site) : row W i = (5:ℝ) • vertex W i := by
  simp only [vertex, smul_smul]
  norm_num

def defect (i j : Site) : E :=
  if i = j then 0 else W i j - vertex W i - vertex W j

lemma reflect (h : ∀ i j, W i j = W j i) (i j : Site) :
    defect W i j = defect W j i := by
  by_cases e : i = j
  · subst j; rfl
  · simp only [defect, if_neg e, if_neg (Ne.symm e)]
    rw [h i j]; abel

lemma row_defect (hs : ∑ i, row W i = 0) (hd : ∀ i, W i i = 0) (i : Site) :
    ∑ j, defect W i j = 0 := by
  have h (j : Site) : defect W i j = W i j - vertex W i - vertex W j +
      (if j = i then (2:ℝ) • vertex W i else 0) := by
    by_cases e : i = j
    · subst j; simp only [defect, if_true, hd]; module
    · simp [defect, e, Ne.symm e]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, centered W hs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  change row W i - (7:ℕ) • vertex W i - 0 + (2:ℝ) • vertex W i = 0
  rw [row_factor W]
  module

lemma row_dot (he : ∑ i, ‖row W i‖^2 = 45) :
    ∑ i, ∑ j, ⟪vertex W i, W i j⟫_ℝ = 9 := by
  simp only [← inner_sum, vertex, real_inner_smul_left, ← Finset.mul_sum]
  change (1/5:ℝ) * ∑ i, ⟪row W i, row W i⟫_ℝ = 9
  simp only [real_inner_self_eq_norm_sq, he]
  norm_num

lemma total_dot (hd : ∀ i, W i i = 0) (h : ∀ i j, W i j = W j i)
    (he : ∑ i, ‖row W i‖^2 = 45) (hw : ∑ i, ∑ j, ‖W i j‖^2 = 18) :
    ∑ i, ∑ j, ⟪defect W i j, W i j⟫_ℝ = 0 := by
  have a (i j : Site) :
      ⟪defect W i j, W i j⟫_ℝ = ‖W i j‖^2 - ⟪vertex W i, W i j⟫_ℝ -
        ⟪vertex W j, W i j⟫_ℝ := by
    by_cases e : i = j
    · subst j; simp [hd]
    · simp only [defect, if_neg e, inner_sub_left, real_inner_self_eq_norm_sq]
  have b : ∑ i, ∑ j, ⟪vertex W j, W i j⟫_ℝ = 9 := by
    rw [Finset.sum_comm]
    rw [← row_dot W he]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [h i j]
  simp only [a, Finset.sum_sub_distrib, hw, row_dot W he, b]
  norm_num

theorem additive (hd : ∀ i, W i i = 0) (h : ∀ i j, W i j = W j i)
    (hs : ∑ i, row W i = 0) (he : ∑ i, ‖row W i‖^2 = 45)
    (hw : ∑ i, ∑ j, ‖W i j‖^2 = 18) {i j : Site} (hne : i ≠ j) :
    W i j = vertex W i + vertex W j := by
  have a (k l : Site) : ‖defect W k l‖^2 =
      ⟪defect W k l, W k l⟫_ℝ - ⟪defect W k l, vertex W k⟫_ℝ -
        ⟪defect W k l, vertex W l⟫_ℝ := by
    by_cases e : k = l
    · subst l; simp [defect]
    · rw [← real_inner_self_eq_norm_sq]
      conv_lhs => arg 2; rw [defect, if_neg e]
      rw [inner_sub_right, inner_sub_right]
  have b : ∑ k, ∑ l, ⟪defect W k l, vertex W l⟫_ℝ = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    simp_rw [fun k => reflect W h k l]
    rw [← sum_inner, row_defect W hs hd, inner_zero_left]
  have e : ∑ k, ∑ l, ‖defect W k l‖^2 = 0 := by
    simp only [a, Finset.sum_sub_distrib, total_dot W hd h he hw, b]
    simp only [← sum_inner, row_defect W hs hd, inner_zero_left, Finset.sum_const_zero,
      sub_zero]
  have t := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg ‖defect W k l‖))).mp e i (mem_univ _)
  have u := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => sq_nonneg ‖defect W i l‖)).mp t j (mem_univ _)
  have v : defect W i j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp u)
  rw [defect, if_neg hne] at v
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp v)

lemma incidence (hd : ∀ i, W i i = 0) (h : ∀ i j, W i j = W j i)
    (hs : ∑ i, row W i = 0) (he : ∑ i, ‖row W i‖^2 = 45)
    (hw : ∑ i, ∑ j, ‖W i j‖^2 = 18) (i : Site) :
    ∑ j, ‖W i j‖^2 = 3 * ‖vertex W i‖^2 + 9/5 := by
  have a (j : Site) : ‖W i j‖^2 =
      ‖vertex W i‖^2 + 2 * ⟪vertex W i, vertex W j⟫_ℝ + ‖vertex W j‖^2 -
      (if j = i then 4 * ‖vertex W i‖^2 else 0) := by
    by_cases e : i = j
    · subst j
      rw [if_pos rfl, hd, norm_zero, real_inner_self_eq_norm_sq]
      ring
    · rw [if_neg (Ne.symm e), sub_zero, additive W hd h hs he hw e, norm_add_sq_real]
  simp only [a, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, ← inner_sum,
    centered W hs, inner_zero_right, vertex_energy W he, sum_ite_eq',
    mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem vertex_bound (hd : ∀ i, W i i = 0) (h : ∀ i j, W i j = W j i)
    (hs : ∑ i, row W i = 0) (he : ∑ i, ‖row W i‖^2 = 45)
    (hw : ∑ i, ∑ j, ‖W i j‖^2 = 18) (i : Site)
    (hp : ‖row W i‖^2 ≤ 3 * ∑ j, ‖W i j‖^2) :
    ‖vertex W i‖^2 ≤ 27/80 := by
  rw [row_factor W, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<5),
    mul_pow, incidence W hd h hs he hw] at hp
  linarith

theorem pointwise_orthogonal (hd : ∀ i, W i i = 0) (h : ∀ i j, W i j = W j i)
    (hs : ∑ i, row W i = 0) (he : ∑ i, ‖row W i‖^2 = 45)
    (hw : ∑ i, ∑ j, ‖W i j‖^2 = 18) (i j : Site) (v : E)
    (orth : ∀ k, ⟪W i k, v⟫_ℝ = 0) :
    ⟪vertex W j, v⟫_ℝ = 0 := by
  have a : ⟪vertex W i, v⟫_ℝ = 0 := by
    simp [vertex, row, real_inner_smul_left, sum_inner, orth]
  by_cases e : i = j
  · exact e ▸ a
  · have b := orth j
    rwa [additive W hd h hs he hw e, inner_add_left, a, zero_add] at b

end
end Q733.Cubic
