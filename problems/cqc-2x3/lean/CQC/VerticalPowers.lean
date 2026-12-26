import CQC.VerticalSeries
import Mathlib.Algebra.GeomSum

/-! Polynomial formulas at the axes. The geometric convolution
evaluates a divided difference even when the endpoints coincide. -/
noncomputable section
namespace CQC.Cover.Vertical
open MeasureTheory Set Finset CQC.MomentLift

theorem convolution_succ (s t : ℝ) (n : ℕ) :
    convolution (n+1) s t = t^(n+1)+s*convolution n s t := by
  rw [convolution,sum_range_succ',convolution,mul_sum,add_comm]
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  refine congrArg (t^(n+1) + ·) (sum_congr rfl fun i _ => ?_)
  rw [pow_succ',mul_assoc]

theorem convolution_product (a b : ℝ) (n : ℕ) :
    b*convolution n a (a+b) = (a+b)^(n+1)-a^(n+1) := by
  have he := geom_sum₂_mul a (a+b) (n+1)
  simp only [Nat.add_sub_cancel] at he
  rw [convolution]
  linarith only [he]

theorem polynomial_identity (a b : ℝ) (n : ℕ) :
    b*(convolution n b (a+b)+convolution n a (a+b)) =
      convolution (n+1) b (a+b) - a^(n+1) := by
  rw [mul_add,convolution_product,convolution_succ]
  ring

def affinePower (s t : ℝ) (n : ℕ) :=
  ∫ p : UnitParam, (p.val*s+t)^n ∂law

theorem affine_integrable (s t : ℝ) (n : ℕ) :
    Integrable (fun p : UnitParam => (p.val*s+t)^n) law :=
  (show Continuous (fun p : UnitParam => (p.val*s+t)^n) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem affine_integral (s t : ℝ) (n : ℕ) :
    s*(((n:ℝ)+1)*affinePower s t n) = (s+t)^(n+1)-t^(n+1) := by
  have eq : affinePower s t n = ∫ p in (0:ℝ)..1, (p*s+t)^n := by
    have he : affinePower s t n = ∫ p in Icc (0:ℝ) 1, (p*s+t)^n :=
      integral_subtype_comap measurableSet_Icc (fun p : ℝ => (p*s+t)^n)
    rw [he,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
  have hd (p : ℝ) (_ : p ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x : ℝ => (x*s+t)^(n+1)) (s*(((n:ℝ)+1)*(p*s+t)^n)) p := by
    have h := (((hasDerivAt_id' p).mul_const s).add_const t).pow (n+1)
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,one_mul] at h
    rw [mul_comm s]
    exact h
  have hc : Continuous (fun p : ℝ => s*(((n:ℝ)+1)*(p*s+t)^n)) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  simpa only [eq,intervalIntegral.integral_const_mul,one_mul,zero_mul,zero_add] using he

theorem affine_eval (s t : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*affinePower s t n = convolution n t (s+t) := by
  by_cases hs : s = 0
  · subst s
    simp [affinePower,convolution_self]
  apply mul_left_cancel₀ hs
  rw [affine_integral,add_comm s t,convolution_product]

end CQC.Cover.Vertical
