import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weighted determinant inequality for the Lie bracket volume estimate.
    The inputs x and y are the squared singular values. -/
namespace AlternatingLinks
open scoped BigOperators

theorem weighted_entry {x y t n m : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (hn : 0 < n)
    (hm : 0 ≤ m) (h : x * y * m ≤ t) :
    m * Real.log x + m * Real.log y ≤
        m * (Real.log t + Real.log n - 1) + n⁻¹ := by
  rcases hm.eq_or_lt with hzero | hpos
  · subst m
    simpa using (inv_pos.mpr hn).le
  have hlog := (Real.log_le_log_iff (mul_pos (mul_pos hx hy) hpos) ht).2 h
  rw [Real.log_mul (mul_pos hx hy).ne' hpos.ne', Real.log_mul hx.ne' hy.ne'] at hlog
  have hr := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hn hpos))
  rw [Real.log_inv, Real.log_mul hn.ne' hpos.ne'] at hr
  have hcancel : m * (n * m)⁻¹ = n⁻¹ := by
    field_simp
    exact mul_comm m n
  linarith only [mul_le_mul_of_nonneg_left hlog hm,
    mul_le_mul_of_nonneg_left hr hm, hcancel]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem log_determinant (x y : ι → ℝ) (m : ι → ι → ℝ) {t : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (ht : 0 < t)
    (hm : ∀ i j, 0 ≤ m i j) (hr : ∀ i, ∑ j, m i j = 1)
    (hc : ∀ j, ∑ i, m i j = 1)
    (h : ∀ i j, x i * y j * m i j ≤ t) :
    (∑ i, Real.log (x i)) + (∑ j, Real.log (y j)) ≤
      (Fintype.card ι : ℝ) * (Real.log t + Real.log (Fintype.card ι)) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  let z := Real.log t + Real.log n - 1
  have hs :
      (∑ i, ∑ j, (m i j * Real.log (x i) + m i j * Real.log (y j))) ≤
      ∑ i, ∑ j, (m i j * z + n⁻¹) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      weighted_entry (hx i) (hy j) ht hn (hm i j) (h i j)
  have ha : (∑ i, ∑ j, m i j * Real.log (x i)) = ∑ i, Real.log (x i) := by
    simp_rw [← Finset.sum_mul, hr, one_mul]
  have hb : (∑ i, ∑ j, m i j * Real.log (y j)) = ∑ j, Real.log (y j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hc, one_mul]
  have hd : (∑ i : ι, ∑ j : ι, (m i j * z + n⁻¹)) = n * (z + 1) := by
    have hu (i : ι) : (∑ j, (m i j * z + n⁻¹)) = z + 1 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hr, one_mul, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
      change z + n * n⁻¹ = z + 1
      rw [mul_inv_cancel₀ hn.ne']
    simp_rw [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [hd] at hs
  simp_rw [Finset.sum_add_distrib, ha, hb] at hs
  simpa only [z, n, sub_add_cancel] using hs

theorem determinant_bound (x y : ι → ℝ) (m : ι → ι → ℝ) {t : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (ht : 0 < t)
    (hm : ∀ i j, 0 ≤ m i j) (hr : ∀ i, ∑ j, m i j = 1)
    (hc : ∀ j, ∑ i, m i j = 1)
    (h : ∀ i j, x i * y j * m i j ≤ t) :
    (∏ i, x i) * (∏ j, y j) ≤
       (t * Fintype.card ι) ^ Fintype.card ι := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hX : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hx i
  have hY : 0 < ∏ j, y j := Finset.prod_pos fun j _ => hy j
  apply (Real.log_le_log_iff (mul_pos hX hY) (pow_pos (mul_pos ht hn) _)).mp
  rw [Real.log_mul hX.ne' hY.ne', Real.log_prod _ x (fun i _ => (hx i).ne'),
      Real.log_prod _ y (fun j _ => (hy j).ne'), Real.log_pow,
      Real.log_mul ht.ne' hn.ne']
  exact log_determinant x y m hx hy ht hm hr hc h

#print axioms weighted_entry
#print axioms log_determinant
#print axioms determinant_bound
end AlternatingLinks

