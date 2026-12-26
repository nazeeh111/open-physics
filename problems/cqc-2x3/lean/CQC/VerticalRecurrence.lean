import CQC.VerticalPolynomial

/-! The recurrences in the table, including their polynomial
values at the two axes. The paper's index j equals n + 1. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset

def base (s t : ℝ) (n : ℕ) := convolution n s (s+t)
def both (s t : ℝ) (n : ℕ) := base t s n + base s t n

theorem convolution_next (a b : ℝ) (n : ℕ) :
    convolution (n+1) a b = b * convolution n a b + a^(n+1) := by
  rw [convolution,sum_range_succ,convolution,mul_sum,Nat.sub_self,pow_zero,mul_one]
  refine congrArg (· + a^(n+1)) (sum_congr rfl fun i hi => ?_)
  have he : n+1-i = n-i+1 := by have := mem_range.mp hi; omega
  rw [he,pow_succ']
  ring

theorem base_zero (s t : ℝ) : base s t 0 = 1 := by simp [base,convolution]

theorem base_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ base s t n := by
  unfold base convolution
  exact sum_nonneg fun i _ => by positivity

theorem base_next (s t : ℝ) (n : ℕ) :
    base s t (n+1) = (s+t)*base s t n + s^(n+1) :=
  convolution_next _ _ _

theorem both_swap (s t : ℝ) (n : ℕ) : both t s n = both s t n := by
  rw [both,both,add_comm]

theorem both_next (s t : ℝ) (n : ℕ) :
    both s t (n+1) = (s+t)*both s t n + s^(n+1)+t^(n+1) := by
  rw [both,both,base_next,base_next]
  ring

theorem both_product (s t : ℝ) (n : ℕ) :
    s*both s t n + t^(n+1) = base s t (n+1) := by
  have he := polynomial_identity t s n
  rw [both,base,base,base,add_comm _ (convolution n s _),add_comm s t]
  exact (eq_sub_iff_add_eq.mp he)

theorem k_base (s t : ℝ) (n : ℕ) :
    kTerm s t n = (both s t n/((n:ℝ)+2)-c*t^n)/(2*(n:ℝ)+3) := by
  rw [k_eval,kPolynomial,both,base,base,add_comm t s]

theorem w_base (s t : ℝ) (n : ℕ) :
    wTerm s t n = (base t s n-c*((n:ℝ)+1)*t^n)/(2*(n:ℝ)+3) := by
  rw [w_eval,wPolynomial,base,add_comm t s]

theorem d_base (s t : ℝ) (n : ℕ) :
    termD s t n = (base s t n-c*t^n)/(2*(n:ℝ)+3) := rfl

end CQC.Cover.Vertical
