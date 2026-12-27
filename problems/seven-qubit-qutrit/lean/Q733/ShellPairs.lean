import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic parts of the distance-two, four and six cases when testing a
second outcome. The inputs to these lemmas are the indicated coordinate
identities, rather than a formalisation of all physical measurements. -/
namespace Q733.ShellPairs
noncomputable section
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 1500000

theorem unit_equality {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (an : ∑ i, Complex.normSq (a i) = 1)
    (bn : ∑ i, Complex.normSq (b i) = 1)
    (prod : ∑ i, a i * b i = -1) :
    ∀ i, b i = -conj (a i) := by
  have tip : ∑ i, (a i*b i).re = -1 := by
    have h := congrArg Complex.reAddGroupHom prod
    rw [map_sum] at h
    simpa using h
  have zero : ∑ i, Complex.normSq (b i + conj (a i)) = 0 := by
    have id (i : ι) : Complex.normSq (b i + conj (a i)) =
        Complex.normSq (a i) + Complex.normSq (b i) + 2*(a i * b i).re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im, Complex.mul_re]
      ring
    simp_rw [id]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, tip, an, bn]
    norm_num
  intro i
  have bound : Complex.normSq (b i + conj (a i)) ≤ 0 := by
    rw [← zero]
    exact single_le_sum (f := fun j => Complex.normSq (b j + conj (a j)))
      (fun j _ => Complex.normSq_nonneg _) (mem_univ i)
  exact eq_neg_of_add_eq_zero_left (Complex.normSq_eq_zero.mp
    (le_antisymm bound (Complex.normSq_nonneg _)))

theorem adjoint_contradiction (r d : ℝ) (hr : 0 < r) (hd : 0 ≤ d)
    (identity : r + d = 0) : False := by linarith

theorem three_pairs (a b c x y z : ℂ) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : a*y+b*x=0) (ac : a*z+c*x=0) (bc : b*z+c*y=0) :
    x=0 := by
  have p : (2*b*c)*x=0 := by linear_combination c*ab + b*ac - a*bc
  exact (mul_eq_zero.mp p).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hb) hc)

theorem five_set (u v b c r s t w q₁ q₂ : ℂ)
    (hb : q₁=u*r+v*s) (hc : q₂=u*t+v*w)
    (h : c*q₁ + b*q₂ + w*(v*b) + s*(v*c) + t*(u*b) + r*(u*c) = 0) :
    c*q₁+b*q₂=0 := by
  linear_combination h/2 + c*hb/2 + b*hc/2

theorem zero_column (b c r s : ℂ) (hb : b=0) (hc : c≠0)
    (h : c*r+b*s=0) : r=0 := by
  rw [hb,zero_mul,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hc

theorem mass_conflict (x y : ℝ) (hx : 0 < x) (large : y=3*x)
    (small : y=x) : False := by linarith

theorem hafnian_elimination (u x y z a b c p q r : ℂ)
    (e₁ : u*p + x*b + y*a = 0)
    (e₂ : u*q + x*c + z*a = 0)
    (e₃ : u*r + y*c + z*b = 0)
    (e₄ : x*r + y*q + z*p = 0) :
    x*y*c+x*z*b+y*z*a=0 := by
  linear_combination z*e₁/2 + y*e₂/2 + x*e₃/2 - u*e₄/2

theorem zero_choice (a x y : ℂ) (ha : a ≠ 0) (h : x*y*a=0) :
    x=0 ∨ y=0 :=
  mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ha)

theorem four_ratio (a b c d : ℂ)
    (abc : a+b+c=0) (abd : a+b+d=0)
    (acd : a+c+d=0) (bcd : b+c+d=0) :
    a=0 := by
  linear_combination abc/3 + abd/3 + acd/3 - 2*bcd/3

end
end Q733.ShellPairs
