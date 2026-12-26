import Q733.FourCopies
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two diagonal budgets, combination of reciprocal minima and
the sign test for integer combinations of Gram rows. -/
namespace Q733.SparseMass
noncomputable section
open Finset
set_option maxHeartbeats 1400000

theorem diagonal_budgets (a x z : ℝ) (hx : 0 ≤ x) (h : x ≤ a)
    (b : 7/6*a + z < 5/9) :
    (8+2*x+2*z)/4 < 41/18 ∧ (25+7*x+6*z)/2 < 85/6 := by
  constructor <;> linarith

theorem kernel_identity (d : ℝ) :
    (8-2*d)^2 = 8 + 2*(7-2*d) + ((7-2*d)^2 - 7) := by ring

theorem dual_test (q m b : ℝ) (hq : 0 < q) (h : m^2 ≤ q*b)
    (cert : 85*q ≤ 6*m^2) (hb : b < 85/6) : False := by
  linarith [mul_lt_mul_of_pos_left hb hq]

theorem reciprocal_sum (x y p q : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hpq : p+q=1) :
    1/(x+y) ≤ p^2/x + q^2/y := by
  have h : 0 < x+y := add_pos hx hy
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ h (mul_pos hx hy)]
  linarith only [sq_nonneg (p*y-q*x),
    show (p+q)^2*(x*y)=x*y by rw [hpq]; ring]

theorem split_square (u v t s : ℝ) :
    (16*(u+v)-2*u*v)*(16*v*t^2+16*u*s^2+2*u*v*t*s) =
    ((16*v-u*v)*t - (16*u-u*v)*s)^2 + (u*v)*(256-u*v)*(t+s)^2 := by
  ring

theorem parity_budget (u v t s : ℝ) (hu : 0 < u) (hv : 0 < v)
    (a : u ≤ 10) (b : v ≤ 10) (ts : t+s=1)
    (h : 18*(16*v*t^2+16*u*s^2+2*u*v*t*s) < 41*(u*v)) :
    288 < 41*(u+v)-4*u*v := by
  have h1 : 0 < 16*(u+v)-2*u*v := by
    nlinarith [mul_pos hu (show 0 < 16-v by linarith),
               mul_pos hv (show 0 < 16-u by linarith)]
  have k := mul_lt_mul_of_pos_left h h1
  have r := split_square u v t s
  rw [ts, one_pow, mul_one] at r
  have h2 : u*v*288 < u*v*(41*(u+v)-4*u*v) := by
    linarith only [k, r, sq_nonneg ((16*v-u*v)*t - (16*u-u*v)*s)]
  exact lt_of_mul_lt_mul_left h2 (mul_pos hu hv).le

theorem parity_single (u : ℝ) (h : 288 < 41*u) :
    288 < 41*(u+0)-4*u*0 := by simpa using h

theorem monotone_step (x y z : ℝ) (h : x ≤ y) (hz : z ≤ 10) :
    41*(x+z)-4*x*z ≤ 41*(y+z)-4*y*z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 41-4*z by linarith)]

theorem four_clique (u v : ℝ) (budget : 288 < 41*(u+v)-4*u*v)
    (bounds : (u ≤ 30/7 ∧ v ≤ 30/7) ∨ (u ≤ 24/5 ∧ v ≤ 4) ∨
        (u ≤ 21/4 ∧ v ≤ 3) ∨ (u ≤ 96/17 ∧ v ≤ 2) ∨
        (u ≤ 6 ∧ v ≤ 1) ∨ (u ≤ 120/19 ∧ v ≤ 0)) : False := by
  have bad : ∀ x y : ℝ, u ≤ x → v ≤ y → x ≤ 10 → y ≤ 10 →
      41*(x+y)-4*x*y ≤ 288 → False := by
    intro x y a b h k e
    linarith [monotone_step u x v a (b.trans k),monotone_step v y x b h]
  rcases bounds with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    exact bad _ _ a b (by norm_num) (by norm_num) (by norm_num)

end
end Q733.SparseMass
