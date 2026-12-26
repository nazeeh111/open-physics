import CQC.VerticalKernel
import Mathlib.Algebra.GeomSum

/-! A power comparison for each finite truncation. The argument
uses geometric sums and works with any nonnegative pivot, including
a pivot outside the convergence disk. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset

variable {a b u v : ℝ}

theorem power_difference (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : u ≤ v) (n : ℕ) :
    v^n-u^n ≤ (a+v)^n-(a+u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := mul_le_mul ih (le_add_of_nonneg_left ha : v ≤ a+v)
      (hu.trans hv) (sub_nonneg.mpr (pow_le_pow_left₀ (add_nonneg ha hu)
        (add_le_add le_rfl hv) n))
    have hf := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu
      (le_add_of_nonneg_left ha) n) (sub_nonneg.mpr hv)
    simp only [pow_succ]
    linarith only [he,hf]

def chord (a b v : ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), ((a+v)^i*(a+b)^(n-i)-c*(v^i*b^(n-i)))

theorem chord_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : u ≤ v) (n : ℕ) :
    chord a b u n ≤ chord a b v n := by
  refine sum_le_sum fun i _ => ?_
  have he : c*b^(n-i) ≤ (a+b)^(n-i) :=
    le_trans (mul_le_of_le_one_left (pow_nonneg hb _) (by norm_num [c]))
      (pow_le_pow_left₀ hb (le_add_of_nonneg_left ha) _)
  have hf := mul_le_mul (power_difference ha hu hv i) he
    (mul_nonneg (by norm_num [c]) (pow_nonneg hb _))
    (sub_nonneg.mpr (pow_le_pow_left₀ (add_nonneg ha hu) (add_le_add le_rfl hv) i))
  linarith only [hf]

theorem chord_value (a b v : ℝ) (n : ℕ) :
    chord a b v n * (v-b) =
      (a+v)^(n+1)-(a+b)^(n+1)-c*(v^(n+1)-b^(n+1)) := by
  have he := geom_sum₂_mul (a+v) (a+b) (n+1)
  have hf := geom_sum₂_mul v b (n+1)
  simp only [Nat.add_sub_cancel] at he hf
  rw [show a+v-(a+b)=v-b by ring] at he
  rw [chord,sum_sub_distrib,← mul_sum,sub_mul,mul_assoc c,he,hf]

theorem chord_contact (a b : ℝ) (n : ℕ) :
    chord a b b n = ((n:ℝ)+1)*((a+b)^n-c*b^n) := by
  have e (i : ℕ) (hi : i ∈ range (n+1)) :
      (a+b)^i*(a+b)^(n-i)-c*(b^i*b^(n-i))=(a+b)^n-c*b^n := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [chord,sum_congr rfl e,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem power_support (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) (n : ℕ) :
    ((n:ℝ)+1)*((a+b)^n-c*b^n)*(v-b) ≤
      (a+v)^(n+1)-(a+b)^(n+1)-c*(v^(n+1)-b^(n+1)) := by
  rw [← chord_contact,← chord_value]
  rcases le_total b v with h|h
  · exact mul_le_mul_of_nonneg_right (chord_mono ha hb hb h n) (sub_nonneg.mpr h)
  exact mul_le_mul_of_nonpos_right (chord_mono ha hb hv h n) (sub_nonpos.mpr h)

end CQC.Cover.Vertical
