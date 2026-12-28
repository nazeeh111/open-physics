import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp finite charge in the three-site proof

These results start from real count discrepancies. Multiplication by
the number k of slots keeps the sharp constant integral. The statements
do not assume positivity of k or perform division by k.
-/

noncomputable section
open Finset

namespace ThreeSites

/-- The numerator of floor(k^2/4)/k. -/
def cuts (k : ℕ) : ℕ := (k / 2) * (k - k / 2)

theorem cuts_floor (k : ℕ) : cuts k = (k * k) / 4 := by
  unfold cuts
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have ha : k - k / 2 = k / 2 := by omega
    have hb : k * k = 4 * (k / 2 * (k / 2)) := by
      calc
        _ = (2 * (k / 2)) * (2 * (k / 2)) := by congr 1 <;> omega
        _ = _ := by ring
    rw [ha, hb, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  · have ha : k - k / 2 = k / 2 + 1 := by omega
    have hb : k * k = 4 * (k / 2 * (k / 2 + 1)) + 1 := by
      calc
        _ = (2 * (k / 2) + 1) * (2 * (k / 2) + 1) := by congr 1 <;> omega
        _ = _ := by ring
    rw [ha, hb]
    omega

theorem bound_cut (a b k : ℕ) (h : a + b = k) : a * b ≤ cuts k := by
  rw [cuts_floor, Nat.le_div_iff_mul_le (by decide : 0 < 4), ← h]
  nlinarith [sq_nonneg ((a:ℤ) - b)]

variable {k : ℕ} {x y : Fin k → ℝ} {D T a b : ℝ}

/-- A zero-sum list of range D has at most cuts(k) D / k positive mass. -/
theorem positive_mass (hs : ∑ i, x i = 0) (hd : ∀ i j, x i - x j ≤ D)
    (hp : 0 ≤ D) :
    (k : ℝ) * (∑ i, max (x i) 0) ≤ cuts k * D := by
  let A : Finset (Fin k) := univ.filter (fun i => 0 < x i)
  let B : Finset (Fin k) := univ \ A
  have hu : A ⊆ univ := subset_univ _
  have hc : A.card + B.card = k := by
    rw [add_comm, show B = univ \ A from rfl, card_sdiff_add_card_eq_card hu,
      card_univ, Fintype.card_fin]
  have hb : ∑ j ∈ B, x j = -(∑ i ∈ A, x i) := by
    exact eq_neg_of_add_eq_zero_left ((sum_sdiff hu).trans hs)
  have hpos : (∑ i, max (x i) 0) = ∑ i ∈ A, x i := by
    rw [show A = univ.filter (fun i => 0 < x i) from rfl, sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · exact max_eq_left (by assumption : 0 < x i).le
    · exact max_eq_right (le_of_not_gt (by assumption))
  have hsum : (∑ i ∈ A, ∑ j ∈ B, (x i - x j)) ≤ ∑ _i ∈ A, ∑ _j ∈ B, D :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hd i j
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hb] at hsum
  have hk : (k : ℝ) = A.card + (B.card : ℝ) := by exact_mod_cast hc.symm
  have hit : (A.card:ℝ) * B.card ≤ cuts k := by exact_mod_cast bound_cut _ _ _ hc
  rw [hpos, hk]
  exact le_trans (by linarith : ((A.card : ℝ) + B.card) * (∑ i ∈ A, x i) ≤
    (A.card : ℝ) * B.card * D) (mul_le_mul_of_nonneg_right hit hp)

/-- Starting both lists in the same slot makes both errors nondecreasing.
The loss at two different endpoints is controlled by a single range. -/
theorem two_ends (sx : ∑ i, x i = 0) (sy : ∑ i, y i = 0)
    (mx : Monotone x) (my : Monotone y)
    (rx : ∀ i j, x i - x j ≤ 1) (ry : ∀ i j, y i - y j ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (k : ℝ) * (∑ i, max (a * x i) (b * y i)) ≤ cuts k * max a b := by
  let z := fun i => a * x i - b * y i
  have hz : ∑ i, z i = 0 := by simp [z, sum_sub_distrib, ← mul_sum, sx, sy]
  have hr : ∀ i j, z i - z j ≤ max a b := by
    intro i j
    dsimp [z]
    rcases le_total i j with h | h
    · apply le_trans _ (le_max_right _ _)
      nlinarith [mul_le_mul_of_nonneg_left (mx h) ha,
        mul_le_mul_of_nonneg_left (ry j i) hb]
    · apply le_trans _ (le_max_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left (my h) hb,
        mul_le_mul_of_nonneg_left (rx i j) ha]
  have hv : ∀ i, max (a * x i) (b * y i) = max (z i) 0 + b * y i := by
    intro i
    dsimp [z]
    rcases le_total (a * x i) (b * y i) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), zero_add]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), sub_add_cancel]
  simp only [hv, sum_add_distrib, ← mul_sum, sy, mul_zero, add_zero]
  exact positive_mass hz hr (ha.trans (le_max_left _ _))

/-- Concatenation balances the whole minority list as well as its final part.
This is the nested charge when the two sites approach the same endpoint. -/
theorem one_end (sx : ∑ i, x i = 0) (sy : ∑ i, y i = 0)
    (rxy : ∀ i j, (x i + y i) - (x j + y j) ≤ 1)
    (ry : ∀ i j, y i - y j ≤ 1) (ha : 0 ≤ a) (ht : a ≤ T) :
    (k : ℝ) * (∑ i, (a * max (x i + y i) 0 + (T - a) * max (y i) 0)) ≤
      cuts k * T := by
  have s : ∑ i, (x i + y i) = 0 := by rw [sum_add_distrib, sx, sy, zero_add]
  have hl := positive_mass (x := fun i => x i + y i) s rxy zero_le_one
  have hr := positive_mass sy ry zero_le_one
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht)]

#print axioms cuts_floor
#print axioms bound_cut
#print axioms positive_mass
#print axioms two_ends
#print axioms one_end

end ThreeSites
