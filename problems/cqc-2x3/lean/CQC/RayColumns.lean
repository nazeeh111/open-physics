import CQC.RayCost

/-! Lower bound the entropy loss by a sum of local Gram costs.
The comparison with a rank-one approximation needs no normalization
of its two coefficients, even when the measured column is empty. -/

noncomputable section
namespace CQC.Ray
open CQC.Entropy Finset
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

def columns (D F : I → ℂ) : Form where
  a := ∑ i, ‖D i‖^2
  b := ∑ i, ‖F i‖^2
  c := ∑ i, (conj (D i) * F i).re

theorem columns_val (D F : I → ℂ) (u v : ℝ) :
    (columns D F).val u v = ∑ i, ‖(u:ℂ)*D i+(v:ℂ)*F i‖^2 := by
  simp only [columns,Form.val,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem columns_pos (D F : I → ℂ) : 0 ≤ (columns D F).low := by
  apply Form.low_nonneg
  intro u v
  rw [columns_val]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem rotate_pair (x y : ℂ) (r s : ℝ) :
    ‖(s:ℂ)*x+((-r:ℝ):ℂ)*y‖^2 + ‖(r:ℂ)*x+(s:ℂ)*y‖^2 =
      (‖x‖^2+‖y‖^2)*(s^2+(-r)^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem column_loss (D F T : I → ℂ) (r s : ℝ) :
    (columns D F).low ≤
      ∑ i, (‖D i-(r:ℂ)*T i‖^2+‖F i-(s:ℂ)*T i‖^2) := by
  by_cases h : 0 < s^2 + (-r)^2
  · apply le_of_mul_le_mul_right _ h
    have he := (columns D F).lower s (-r)
    rw [columns_val] at he
    apply he.trans
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    have e : (s:ℂ)*D i+((-r:ℝ):ℂ)*F i =
        (s:ℂ)*(D i-(r:ℂ)*T i)+((-r:ℝ):ℂ)*(F i-(s:ℂ)*T i) := by
      push_cast
      ring
    rw [e,← rotate_pair]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hr : r = 0 := by nlinarith only [h,sq_nonneg s]
  have hs : s = 0 := by nlinarith only [h,sq_nonneg r]
  apply (columns D F).low_le_first.trans
  simp only [columns,hr,hs,Complex.ofReal_zero,zero_mul,sub_zero]
  exact sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)

theorem sum_loss (D : Fin 2 → I → I → ℂ) (T : I → I → ℂ) (r : Fin 2 → I → ℝ) :
    (∑ k, (columns (fun i => D 0 i k) (fun i => D 1 i k)).low) ≤
      ∑ j, ∑ i, ∑ k, ‖D j i k-(r j k : ℂ)*T i k‖^2 := by
  rw [Fin.sum_univ_two]
  have h := sum_le_sum (s := (univ : Finset I)) fun k _ =>
    column_loss (fun i => D 0 i k) (fun i => D 1 i k) (fun i => T i k) (r 0 k) (r 1 k)
  apply h.trans
  rw [sum_comm]
  simp only [sum_add_distrib,le_refl]

end CQC.Ray
