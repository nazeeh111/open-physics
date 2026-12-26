import CQC.VerticalChord
import CQC.VerticalCoefficients

/-! Increment comparisons for the nonnegative series. Both the
reference value and the increment can increase. This form avoids
division by the displacement. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset

variable {x y a b s t : ℝ}

theorem power_step (hx : 0 ≤ x) (hy : x ≤ y) (ha : x ≤ a) (hb : y-x ≤ b-a) (n : ℕ) :
    y^n-x^n ≤ b^n-a^n := by
  have he := power_difference (sub_nonneg.mpr ha) hx hy n
  rw [sub_add_cancel] at he
  exact he.trans (sub_le_sub (pow_le_pow_left₀
    (add_nonneg (sub_nonneg.mpr ha) (hx.trans hy)) (by linarith only [hb]) n) le_rfl)

theorem monomial_step (hx : 0 ≤ x) (hy : x ≤ y) (ha : x ≤ a) (hb : y-x ≤ b-a)
    (i j : ℕ) : y^i*b^j-x^i*a^j ≤ b^(i+j)-a^(i+j) := by
  have hab : a ≤ b := by linarith
  have ha' := hx.trans ha
  have h₁ := mul_le_mul_of_nonneg_right (power_step hx hy ha hb i)
    (pow_nonneg (ha'.trans hab) j)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx ha i)
    (sub_nonneg.mpr (pow_le_pow_left₀ ha' hab j))
  rw [pow_add,pow_add]
  linarith only [h₁,h₂]

theorem conv_step (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a ≤ s) (ht : b ≤ t) (n : ℕ) :
    (s+t)^n-(a+b)^n ≤ convolution n s (s+t)-convolution n a (a+b) ∧
    convolution n s (s+t)-convolution n a (a+b) ≤
      ((n:ℝ)+1)*((s+t)^n-(a+b)^n) := by
  let f (i : ℕ) := s^i*(s+t)^(n-i)-a^i*(a+b)^(n-i)
  have h₀ (i : ℕ) (_ : i ∈ range (n+1)) : 0 ≤ f i :=
    sub_nonneg.mpr (mul_le_mul (pow_le_pow_left₀ ha hs _)
      (pow_le_pow_left₀ (add_nonneg ha hb) (add_le_add hs ht) _)
      (pow_nonneg (add_nonneg ha hb) _) (pow_nonneg (ha.trans hs) _))
  have h₁ (i : ℕ) (hi : i ∈ range (n+1)) :
      f i ≤ (s+t)^n-(a+b)^n := by
    have h := monomial_step ha hs (le_add_of_nonneg_right hb)
      (show s-a ≤ s+t-(a+b) by linarith only [ht]) i (n-i)
    rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))] at h
  rw [convolution,convolution,← sum_sub_distrib]
  have l := single_le_sum h₀ (mem_range.mpr (Nat.zero_lt_succ n))
  have u := sum_le_sum h₁
  simpa only [f,pow_zero,one_mul,Nat.sub_zero,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] using And.intro l u

theorem term_step (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a ≤ s) (ht : b ≤ t) (n : ℕ) :
    (0 ≤ termD s t n-termD a b n ∧ termD s t n-termD a b n ≤ (s+t)^n-(a+b)^n) ∧
    (0 ≤ termW s t n-termW a b n ∧ termW s t n-termW a b n ≤ (s+t)^n-(a+b)^n) := by
  have hi : 0 ≤ t^n-b^n := sub_nonneg.mpr (pow_le_pow_left₀ hb ht _)
  have hj : t^n-b^n ≤ (s+t)^n-(a+b)^n :=
    power_step hb ht (le_add_of_nonneg_left ha) (by linarith) _
  have hk := hi.trans hj
  have hc : 0 ≤ c*(t^n-b^n) := mul_nonneg (by norm_num [c]) hi
  have hd : c*(t^n-b^n) ≤ (s+t)^n-(a+b)^n :=
    (mul_le_of_le_one_left hi (by norm_num [c])).trans hj
  obtain ⟨h₀,h₁⟩ := conv_step ha hb hs ht n
  have hm := mul_nonneg (by positivity : 0 ≤ (n:ℝ)+2) hk
  have hp : 0 < 2*(n:ℝ)+3 := by positivity
  simp only [termD,termW,coefficientD,coefficientW,← sub_div,le_div_iff₀ hp,
    div_le_iff₀ hp,zero_mul]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h₀,hd]
  · linarith only [h₁,hc,hm]
  · linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (n:ℝ)+1)]
  linarith only [hm,mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) hc]

end CQC.Cover.Vertical
