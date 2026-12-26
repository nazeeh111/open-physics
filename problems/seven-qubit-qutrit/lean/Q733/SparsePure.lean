import Q733.Physical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Saturated product outcomes and transition sums. The coefficients
in the first two identities denote unscaled amplitudes. -/
namespace Q733.SparsePure
noncomputable section
open Finset
set_option maxHeartbeats 1000000

theorem point_limit (p r : ℝ) (h : 16*p+r=2) (hr : 0 ≤ r) :
    p ≤ 1/8 := by linarith

theorem forced_weight {ι : Type*} (S : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i ∈ S, 0 < p i)
    (h : ∑ i ∈ S, p i * (w i - 4)^2 = 0) :
    ∀ i ∈ S, w i = 4 := by
  intro i hi
  have h₁ := single_le_sum (f := fun j => p j * (w j - 4)^2)
    (fun j hj => mul_nonneg (hp j hj).le (sq_nonneg _)) hi
  rw [h] at h₁
  by_contra g
  have e : 0 < (w i - 4)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr g)
  exact (not_lt.mpr h₁) (mul_pos (hp i hi) e)

theorem disjoint_amplitudes (a b x y : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a*x+b*y=0) (k : a*x-b*y=0) : x=0 ∧ y=0 := by
  have s : a*x=0 := by linear_combination h/2 + k/2
  have t : b*y=0 := by linear_combination h/2 - k/2
  exact ⟨(mul_eq_zero.mp s).resolve_left ha,(mul_eq_zero.mp t).resolve_left hb⟩

theorem middle_row (a b x u v : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (rows : a*u+b*v=0) (forward : a*x+v=0) (back : b*x+u=0) :
    x=0 := by
  have e : (2*a*b)*x=0 := by
    linear_combination b*forward + a*back - rows
  exact (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) ha) hb)

theorem middle_sum {ι : Type*} (S : Finset ι) (a b x : ℂ)
    (c u v : ι → ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (rows : ∀ j ∈ S, a*u j+b*v j=0)
    (f : a*x+(∑ j ∈ S, c j*v j)=0) (g : b*x+(∑ j ∈ S, c j*u j)=0) :
    x=0 := by
  apply middle_row a b x _ _ ha hb _ f g
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_eq_zero
  intro j hj
  linear_combination c j * rows j hj

theorem odd_triple (p₀ p₁ p₂ p₃ : ℝ)
    (t : p₀+p₁+p₂+p₃ = 1)
    (m : p₁+2*p₂+3*p₃ = 3/2) (v : 2*p₂+6*p₃ = 3/2)
    (z : p₀ = 0) : p₂=0 ∧ p₁=3/4 ∧ p₃=1/4 := by
  constructor
  · linarith
  constructor <;> linarith

theorem cell_size (u v : ℝ) (a : u < 1/8) (b : v < 1/8) :
    u+v < 1/4 := by linarith

theorem pair_incidence (n : ℕ) (h : 2*21 ≤ 3*(n-1)) : 15 ≤ n := by
  by_contra bad
  have e : n ≤ 14 := Nat.le_of_lt_succ (lt_of_not_ge bad)
  have j : n-1 ≤ 14-1 := Nat.sub_le_sub_right e 1
  have k := Nat.mul_le_mul_left 3 j
  exact (by decide : ¬ (2*21 ≤ 3*(14-1))) (h.trans k)

end
end Q733.SparsePure
