import CQC.VerticalOutside
import CQC.VerticalPowers

/-! The summands in the two series of Section 6. These are
polynomial identities on the closed quadrant. No special value is
assigned by dividing at an axis. -/
noncomputable section
namespace CQC.Cover.Vertical
open MeasureTheory CQC.MomentLift

def kPolynomial (s t : ℝ) (n : ℕ) :=
  ((convolution n t (s+t)+convolution n s (s+t))/((n:ℝ)+2)-c*t^n)/(2*(n:ℝ)+3)

def wPolynomial (s t : ℝ) (n : ℕ) :=
  (convolution n t (s+t)-c*((n:ℝ)+1)*t^n)/(2*(n:ℝ)+3)

private theorem constant_mean (x : ℝ) : (∫ _ : UnitParam, x ∂law) = x := by simp

theorem w_eval (s t : ℝ) (n : ℕ) : wTerm s t n = wPolynomial s t n := by
  rw [wTerm,wPolynomial,← affine_eval]
  simp only [termW,coefficientW,integral_div,integral_const_mul]
  rw [integral_sub (affine_integrable s t n) (integrable_const _)]
  rw [constant_mean]
  change (((n:ℝ)+1)*(affinePower s t n-c*t^n))/(2*(n:ℝ)+3) = _
  ring

theorem k_axis (s : ℝ) (n : ℕ) : kTerm s 0 n = kPolynomial s 0 n := by
  have he (a : ℝ) : coefficientD a 0 n = ((n:ℝ)+1)*(a+0)^n-c*0^n := by
    simp only [coefficientD,add_zero,convolution_self]
  have hv : convolution n 0 (s+0) = s^n := by
    rw [← affine_eval]
    simp only [affinePower,add_zero,mul_pow,integral_mul_const,unit_power]
    have h : 0 < (n:ℝ)+1 := by positivity
    field_simp
  rw [kTerm,kPolynomial]
  simp only [termD,he,integral_div]
  rw [integral_sub ((affine_integrable s 0 n).const_mul _) (integrable_const _),
    integral_const_mul]
  change ( ((n:ℝ)+1)*affinePower s 0 n - (∫ _ : UnitParam, c*0^n ∂law)) / _ = _
  rw [affine_eval,hv,add_zero,convolution_self]
  simp only [constant_mean]
  have h : 0 < (n:ℝ)+2 := by positivity
  congr 2
  field_simp
  ring

theorem k_power (s t : ℝ) (n : ℕ) :
    t*((2*(n:ℝ)+3)*kTerm s t n+c*t^n) =
      affinePower s t (n+1)-affinePower s 0 (n+1) := by
  have hd : 0 < 2*(n:ℝ)+3 := by positivity
  have e (p : UnitParam) :
      t*((2*(n:ℝ)+3)*termD (p.val*s) t n+c*t^n) =
        (p.val*s+t)^(n+1)-(p.val*s+0)^(n+1) := by
    rw [termD,coefficientD,mul_div_cancel₀ _ hd.ne',sub_add_cancel,add_zero,
      convolution_product]
  have he := congrArg (fun f : UnitParam → ℝ => ∫ p, f p ∂law) (funext e)
  dsimp only at he
  rw [integral_const_mul,integral_add ((integrable_inner s t n).1.const_mul _)
    (integrable_const _),integral_const_mul,integral_sub (affine_integrable s t (n+1))
      (affine_integrable s 0 (n+1))] at he
  simpa only [kTerm,affinePower,constant_mean] using he

theorem k_eval (s t : ℝ) (n : ℕ) : kTerm s t n = kPolynomial s t n := by
  by_cases ht : t = 0
  · subst t; exact k_axis s n
  have hz : convolution (n+1) 0 (s+0) = s^(n+1) := by
    rw [convolution_succ,zero_mul,add_zero,add_zero]
  have he := k_power s t n
  have h (v : ℝ) : ((n:ℝ)+2)*affinePower s v (n+1) = convolution (n+1) v (s+v) := by
    rw [← affine_eval,Nat.cast_add,Nat.cast_one]
    ring
  have hc : ((n:ℝ)+2)*(t*((2*(n:ℝ)+3)*kTerm s t n+c*t^n)) =
      t*(convolution n t (s+t)+convolution n s (s+t)) := by
    rw [he,mul_sub,h,h,hz,polynomial_identity]
  have hq : 0 < (n:ℝ)+2 := by positivity
  have hd : 0 < 2*(n:ℝ)+3 := by positivity
  rw [kPolynomial,eq_div_iff hd.ne',eq_sub_iff_add_eq,eq_div_iff hq.ne']
  apply mul_left_cancel₀ ht
  linarith only [hc]

end CQC.Cover.Vertical
