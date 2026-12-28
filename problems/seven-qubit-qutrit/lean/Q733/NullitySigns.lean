import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Scalar inferences for five checks on one codeword. The inputs to the
last lemmas are the conditional expectations derived in the manuscript. -/
namespace Q733.NullitySigns
noncomputable section
open Finset
set_option maxHeartbeats 1200000

theorem cut_entries (a b c z : ℝ) (h : a+b+c=1) (k : b+c+z=1) :
    z=a := by linarith

theorem cost_bound (a b s : ℝ) (h : 5*a+b+4*s/3 ≤ 1) (k : a+b<1) :
    4*a+b+s < 1 := by linarith

theorem small_cost (a b s : ℕ) (h : 0 < a+b+s) :
    (1:ℝ) ≤ 4*(a:ℝ)+(b:ℝ)+(s:ℝ) := by
  have t : (1:ℝ) ≤ (a:ℝ)+(b:ℝ)+(s:ℝ) := by exact_mod_cast h
  linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) s]

theorem select {ι : Type*} [Fintype ι] (p c : ι → ℝ)
    (t : ∑ i, p i = 1)
    (w : ∀ i, 0 ≤ p i) (z : ∑ i, p i * c i < 1) :
    ∃ i, c i < 1 := by
  by_contra he
  have hc (i : ι) : 1 ≤ c i := le_of_not_gt (fun hi => he ⟨i, hi⟩)
  have a : ∑ i, p i ≤ ∑ i, p i * c i :=
    sum_le_sum (fun i _ => le_mul_of_one_le_right (w i) (hc i))
  linarith

theorem sector (x t : ℝ) (ht : 0 ≤ t) (h : x = -t*x) :
    x = 0 := by
  have a : (1+t)*x=0 := by linear_combination h
  exact (mul_eq_zero.mp a).resolve_left (by linarith)

theorem inverse_difference (a b r s : ℝ)
    (hb : 0<b) (h : a*r=b*s) (hr : 0≤r) :
    (a-b)*(r-s) ≤ 0 := by
  have u : b*((a-b)*(r-s)) = -r*(a-b)^2 := by
    linear_combination (a-b)*h
  have v : b*((a-b)*(r-s)) ≤ 0 := by
    rw [u]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  exact le_of_not_gt (fun hw => (not_lt_of_ge v) (mul_pos hb hw))

theorem agree_zero (a b : ℝ) (h : a*b=0) (z : b=0 → a=0) :
    a=0 := (mul_eq_zero.mp h).elim id z

theorem incompatible (a b c d : ℝ)
    (ha : 0 ≤ a*c) (hb : 0 ≤ b*d)
    (h₁ : (a+b)*(c+d) ≤ 0) (h₂ : (a-b)*(c-d) ≤ 0)
    (h₃ : c=0 → a=0) (h₄ : d=0 → b=0) :
    a=0 ∧ b=0 := by
  have h : a*c+b*d ≤ 0 := by linarith
  exact ⟨agree_zero a c (by linarith) h₃, agree_zero b d (by linarith) h₄⟩

theorem balanced (a b c d : ℝ) (h₁ : a+b-c-d=0) (h₂ : a-b-c+d=0) :
    a=c ∧ b=d := by constructor <;> linarith

theorem reversals (a b s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : a = -s*a-(1-s)*b) (h₂ : b = -t*b-(1-t)*a) :
    (a=0 ∧ b=0) ∨ (s=0 ∧ t=0 ∧ a= -b) := by
  have ea : 2*(s+t)*a=0 := by linear_combination (1+t)*h₁ - (1-s)*h₂
  have eb : 2*(s+t)*b=0 := by linear_combination (1+s)*h₂ - (1-t)*h₁
  by_cases h : 2*(s+t)=0
  · have h₃ : s=0 := by linarith
    rw [h₃] at h₁
    exact Or.inr ⟨h₃,by linarith,by linarith⟩
  · exact Or.inl ⟨(mul_eq_zero.mp ea).resolve_left h,
      (mul_eq_zero.mp eb).resolve_left h⟩

theorem common_axis (a b c d : ℝ) (h : a^2+b^2=c^2+d^2) :
    (a+c)*a+(b+d)*b = ((a+c)^2+(b+d)^2)/2 ∧
    (a+c)*c+(b+d)*d = ((a+c)^2+(b+d)^2)/2 := by
  constructor <;> linarith

theorem extremal (a x y : ℝ) (ha : 0<a)
    (hu : x+y=1) (h : a = a*x-a*y) :
    y=0 := by
  have p : 2*a*y=0 := by linear_combination h + a*hu
  exact (mul_eq_zero.mp p).resolve_left (by linarith)

end
end Q733.NullitySigns
