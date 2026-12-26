import Cloning.MomentData
import Cloning.Moments

/-!
# From the exact integer test to the score at the cubic parameter

The matrix interpretation and the degree-dependent dimension estimate
are in the paper. These comparisons use the concrete integer certificate.
-/
namespace Cloning.MomentData

theorem scoreBound {t k p : ℤ} (hm : margin t k p = true) {s : ℝ} (hs : Root s) :
    95598 / 10^9 < k / (t:ℝ) + 8*p / ((t:ℝ)*(s-1)) - s/2 := by
  simp only [margin, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨ht,hp⟩,hm⟩ := hm
  have hp' : 0 ≤ (p:ℝ) := by exact_mod_cast hp
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hu : s < (51970425:ℝ) / 10^7 := by
    have he : 0 < poly ((51970425:ℝ) / 10^7) := by norm_num [poly]
    by_contra! h
    rcases h.eq_or_lt with hh|hh
    · rw [hh, hs.zero] at he
      exact (lt_irrefl _) he
    · have hz := poly_strict (show 5 ≤ (51970425:ℝ)/10^7 by norm_num) hh
      linarith [hs.zero]
  have h0 : 0 < s-1 := by linarith [hs.lo]
  have g : 95598 * (2 * 10000000 * (t:ℝ)*(51970425-10000000)) <
      10^9 * ((2*10000000*k-51970425*t)*(51970425-10000000) +
       16*10000000*10000000*p : ℝ) := by exact_mod_cast hm
  have h1 : 95598 / 10^9 < k / (t:ℝ) +
      8*p / ((t:ℝ)*(51970425/10^7-1)) - (51970425/10^7)/2 := by
    have eq (b : ℝ) : 8 * (p:ℝ) / ((t:ℝ)*b) * t = 8*p/b := by
      rw [mul_comm (t:ℝ) b, ← div_div, div_mul_cancel₀ _ ht'.ne']
    apply (mul_lt_mul_iff_of_pos_right ht').mp
    rw [sub_mul, add_mul, div_mul_cancel₀ _ ht'.ne', eq]
    have hc (x : ℝ) : x / (51970425 / 10^7 - 1) = (400000 / 1678817) * x := by
      rw [div_eq_inv_mul]
      norm_num
    rw [hc]
    norm_num at g ⊢
    linarith only [g]
  have h2 : 8*p / ((t:ℝ)*(51970425/10^7-1)) ≤ 8*p / ((t:ℝ)*(s-1)) := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.le _) ht'.le)
  linarith only [h1,h2,hu]

theorem checkedScore {s : ℝ} (hs : Root s) :
    95598 / 10^9 < total 7 / (total 0 : ℝ) +
      8*total 8 / ((total 0 : ℝ)*(s-1)) - s/2 := by
  have right (a b : Bool) (h : (a && b) = true) : b = true :=
    by cases a <;> cases b <;> simp_all
  exact scoreBound (right checks _ certificate) hs

open Cloning.Moments in
theorem simultaneous {s b : ℝ} (m : ℕ) (hs : Root s) (hb : -4 ≤ b) :
    ∃ x : List Atom, (∀ z ∈ x, 0 < z.t) ∧
      (∀ (f g : ℕ → ℝ), f 4 = g 4 → ∀ k ≤ m,
        (plus k x : ℝ)*f k + minus k x*g k =
        (plus k x : ℝ)*g k + minus k x*f k) ∧
      95 / 1000000 <
        (plus 4 x * (total 7 / (total 0 : ℝ) +
          8*total 8 / ((total 0 : ℝ)*(s-1)) - s/2) + minus 4 x*b) /
           (plus 4 x + minus 4 x : ℝ) := by
  obtain ⟨x,hx,h,g⟩ := matchedOrders m
  have e : (95598:ℝ) / 1000000000 = 95598 / 10^9 := by norm_num
  exact ⟨x,hx,h,g _ _ (e.trans_le (checkedScore hs).le) hb⟩

end Cloning.MomentData
