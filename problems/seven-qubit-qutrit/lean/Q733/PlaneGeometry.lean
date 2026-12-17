import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Scalar and linear-algebraic implications in the pure cubic span argument.
The primitive polynomial gcds and the integer moment certificate are checked
separately. -/

namespace Q733.PlaneGeometry
noncomputable section
open Finset
open scoped InnerProductSpace
set_option maxHeartbeats 900000

theorem square_lengths (K L M A d : ℝ) (ha : 0 < A) (hm : 0 < M)
    (hd : 0 ≤ d)
    (hk : 3*L*M*(3*K-A) = (4*(L+M)+A+K)*d)
    (hl : 3*K*M*(3*L-A) = (4*(K+M)+A+L)*d) : K = L := by
  have h : 3*(A*M+d)*(K-L) = 0 := by
    linarith only [hk,hl]
  have u : 0 < 3*(A*M+d) := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left u.ne')

theorem three_parts (x y z : ℝ) (h : x+y+z = 0)
    (k : x^2 = y^2) (l : x^2 = z^2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have a : (x-y)*(x+y)=0 := by nlinarith only [k]
  have b : (x-z)*(x+z)=0 := by nlinarith only [l]
  rcases mul_eq_zero.mp a with p|p <;> rcases mul_eq_zero.mp b with q|q <;>
    constructor <;> try constructor
  all_goals linarith

theorem path_symmetric (t : ℝ) (h : 1/2 < t)
    (p : t^4*(2*t-1)*(3*t+1)^2*(t+1)^2*(t+2)^4*(t+4)^4 = 0) : False := by
  have a : 0 < t := by linarith
  have b : 0 < 2*t-1 := by linarith
  have u : 0 < t^4*(2*t-1)*(3*t+1)^2*(t+1)^2*(t+2)^4*(t+4)^4 := by
    positivity
  exact u.ne' p

theorem path_unequal (t z : ℝ) (h : 1/2 < t) (x : 0 < t+z) (y : 0 < t-z)
    (p : (2*t+1)*(4*t+3)^2*(t-1)^4*(12*t+23)^6 = 0)
    (q : 9*t^4+82*t^3+35*t^2-56*t-40+(-18*t^2-50*t+29)*z^2+9*z^4 = 0) :
    False := by
  have u : t = 1 := by
    by_contra a
    have b : 0 < t := by linarith
    have d : 0 < (t-1)^4 := by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul]
      exact sq_pos_of_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr a))
    have j : 0 < (2*t+1)*(4*t+3)^2*(t-1)^4*(12*t+23)^6 := by positivity
    exact j.ne' p
  subst t
  have a : z^2 < 1 := by nlinarith only [mul_pos x y]
  have e : (1-z^2)*(30-9*z^2) = 0 := by linarith only [q]
  exact (mul_pos (by linarith : 0 < 1-z^2) (by linarith : 0 < 30-9*z^2)).ne' e

theorem fork_equal (A B e : ℝ) (ha : 0 < A) (hb : 0 < B)
    (bound : 4*e^2 ≤ A*B)
    (rows : (4*A-B)*(A+4*B+4*e)+(A-4*B)*(4*A+B+4*e) = 0) :
    A = B := by
  have lin : -(A+B) ≤ 4*e := by
    by_contra! g
    have z := mul_pos (by linarith : 0 < -(A+B)-4*e)
      (by linarith : 0 < A+B-4*e)
    nlinarith [sq_nonneg (A-B)]
  have h : (A-B)*(8*(A+B)+20*e)=0 := by linarith only [rows]
  have u : 0 < 8*(A+B)+20*e := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right u.ne')

theorem fork_angle (c : ℝ) (h : -1/2 ≤ c)
    (off : 4*(1-c^2) = -3*c*(5+4*c)) : 16*c+15 > 0 ∧ (16*c+15)^2 = 97 := by
  constructor
  · linarith
  · linarith only [off]

/-- The proof only requires an upper bound for the constant coefficient
and an absolute bound for each other coefficient of the final form. -/
theorem final_bound {ι : Type*} (S : Finset ι)
    (a b m : ι → ℝ) (c : ℝ)
    (hm : ∀ i ∈ S, |m i| ≤ 1)
    (ha : ∀ i ∈ S, |a i| ≤ b i)
    (hc : c < -2*10^70)
    (hb : ∑ i ∈ S, b i < 6*10^64)
    (pos : 0 ≤ c + ∑ i ∈ S, a i * m i) : False := by
  have aux : ∑ i ∈ S, a i * m i ≤ ∑ i ∈ S, b i := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    calc
      _ ≤ |a i * m i| := le_abs_self _
      _ = |a i| * |m i| := abs_mul _ _
      _ ≤ |a i| := mul_le_of_le_one_right (abs_nonneg _) (hm i hi)
      _ ≤ b i := ha i hi
  linarith

end
end Q733.PlaneGeometry
