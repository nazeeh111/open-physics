import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The binomial rank estimate and mean cost in the Wilson state count.

The input to the cost estimate is the Hilbert--Schmidt bound for each
derivative of a fixed order and the map lifting a polynomial to the
Gaussian Hilbert space. The calculation here keeps the zeroth-order
term exact. It does not assume that the plaquette variables are independent.
-/
noncomputable section
namespace WilsonCounts
open Finset

def dimLE (m k : ℕ) : ℕ := ∑ i ∈ range (k+1), m.choose i

theorem ratio {m k : ℕ} (hk : 3*(k+1) ≤ m) :
    2 * m.choose k ≤ m.choose (k+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq]
  calc
    _ = m.choose k * (2*(k+1)) := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem dim_bound {m k : ℕ} (hk : 3*k ≤ m) :
    dimLE m k ≤ 2 * m.choose k := by
  induction k with
  | zero => simp [dimLE]
  | succ k ih =>
    have h : dimLE m (k+1) = dimLE m k + m.choose (k+1) :=
      sum_range_succ _ _
    rw [h, two_mul]
    exact Nat.add_le_add_right ((ih (by omega)).trans (ratio hk)) _

theorem rank_bound {m k j : ℕ} (hk : 3*k ≤ m) (hj : j ≤ k) :
    m.choose j * dimLE (m-j) (k-j) ≤ 2 * m.choose k * k.choose j := by
  calc
    _ ≤ m.choose j * (2 * (m-j).choose (k-j)) :=
        Nat.mul_le_mul_left _ (dim_bound (by omega))
    _ = 2 * (m.choose j * (m-j).choose (k-j)) := by ring
    _ = _ := by rw [← Nat.choose_mul (show k ≤ m by omega) hj, mul_assoc]

def cost (m k : ℕ) (d : ℝ) : ℝ :=
  ∑ j ∈ range (k+1),
    if j = 0 then (m.choose k : ℝ)
    else (m.choose j : ℝ) * dimLE (m-j) (k-j) * d^j

theorem cost_bound {m k : ℕ} {d : ℝ} (hk : 3*k ≤ m) (hd : 0 ≤ d) :
    cost m k d ≤ (m.choose k : ℝ) * (1+d)^(2*k) := by
  have step :
      cost m k d + m.choose k ≤ 2 * (m.choose k : ℝ) * (d+1)^k := by
    unfold cost
    rw [add_pow, Finset.mul_sum]
    let z := fun j : ℕ => if j = 0 then (m.choose k : ℝ) else 0
    have hz : ∑ j ∈ range (k+1), z j = m.choose k := by simp [z]
    conv_lhs => rhs; rw [← hz]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    by_cases h0 : j = 0
    · simp [z, h0, two_mul]
    · simp only [z, if_neg h0, add_zero, one_pow, mul_one]
      have h := rank_bound hk (Nat.lt_succ_iff.mp (mem_range.mp hj))
      have hr : (m.choose j : ℝ) * dimLE (m-j) (k-j) ≤
          2 * (m.choose k : ℝ) * k.choose j := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_right hr (pow_nonneg hd j)).trans (le_of_eq (by ring))
  rw [mul_comm 2 k, pow_mul, add_comm (1:ℝ) d]
  linarith only [step, mul_nonneg (Nat.cast_nonneg (m.choose k) : 0 ≤ (m.choose k : ℝ))
    (sq_nonneg ((d+1)^k - 1))]

theorem mean_cost {m k : ℕ} {d B : ℝ} (hk : 3*k ≤ m) (hd : 0 ≤ d)
    (h : B * (m.choose k : ℝ) ≤ cost m k d) :
    B ≤ Real.exp (2 * k * d) := by
  have hp : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (show k ≤ m by omega)
  have hv : B ≤ (1+d)^(2*k) := by
    apply le_of_mul_le_mul_right _ hp
    exact (h.trans (cost_bound hk hd)).trans (le_of_eq (mul_comm _ _))
  have ha : 1+d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  refine hv.trans ((pow_le_pow_left₀ (by positivity) ha _).trans ?_)
  rw [← Real.exp_nat_mul]
  push_cast
  exact le_rfl

#print axioms ratio
#print axioms dim_bound
#print axioms rank_bound
#print axioms cost_bound
#print axioms mean_cost
end WilsonCounts
