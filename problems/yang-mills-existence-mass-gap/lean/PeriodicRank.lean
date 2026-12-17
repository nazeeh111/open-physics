import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities for changing the two end weights of a periodic path,
the count at exact momentum, and threshold exclusion. The trace-kernel
realization, compactness, and reconstruction remain analytic inputs.
-/
namespace PeriodicRank
open Finset
open scoped BigOperators

theorem heat_loss (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) :
    (1-x)^2 ≤ 1-x := by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]

theorem forward_steps (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) (n : ℕ) :
    1 - x^n ≤ (n : ℝ) * (1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ lo hi (n := n)) (sub_nonneg.mpr hi)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

theorem thermal_difference (u v z loss : ℝ)
    (hu : 0 ≤ u) (hv : v ≤ z) (hz : 0 ≤ z)
    (hs : u ≤ z*loss) :
    u*v ≤ z^2*loss := by
  calc
    u*v ≤ u*z := mul_le_mul_of_nonneg_left hv hu
    _ ≤ (z*loss)*z := mul_le_mul_of_nonneg_right hs hz
    _ = z^2*loss := by ring

theorem interval_total_variation (z d r a b : ℝ)
    (hz : 0 < z) (hr : 0 ≤ r) (hs : r^2 = d)
    (h₁ : a^2 ≤ z^2*d) (h₂ : b ≤ d) :
    a/z + b ≤ r + d := by
  have h : a ≤ r*z := by
    have q : a^2 ≤ (r*z)^2 := by rw [mul_pow, hs, mul_comm d]; exact h₁
    nlinarith [mul_nonneg hr hz.le]
  exact add_le_add ((div_le_iff₀ hz).2 h) h₂

variable {I J : Type*}

theorem finite_orbit_bound (s : Finset I) (x y : I → ℝ) (X Y : ℝ)
    (hx : ∑ i ∈ s, (x i)^2 ≤ X^2) (hy : ∑ i ∈ s, (y i)^2 ≤ Y^2)
    (hX : 0 < X) (hY : 0 < Y) :
    ∑ i ∈ s, x i * y i ≤ X*Y := by
  have h : ∀ i, 2*X*Y*(x i*y i) ≤
      Y^2*(x i)^2 + X^2*(y i)^2 := by
    intro i
    nlinarith [sq_nonneg (Y*x i-X*y i)]
  have hs := Finset.sum_le_sum (s := s) (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 2*X*Y by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg Y),
    mul_le_mul_of_nonneg_left hy (sq_nonneg X)]

/-- Failure on every momentum violates the total integrated error bound. -/
theorem common_momentum (mom : Finset I) (windows : Finset J)
    (ideal actual : I → J → ℝ) (c : ℝ)
    (lower : ∀ i ∈ mom, ∀ j ∈ windows, c ≤ ideal i j)
    (small : (∑ i ∈ mom, ∑ j ∈ windows, |ideal i j - actual i j|) <
       (mom.card : ℝ)*c) :
    ∃ i ∈ mom, ∀ j ∈ windows, 0 < actual i j := by
  by_contra fail
  have h : ∀ i ∈ mom, c ≤ ∑ j ∈ windows, |ideal i j-actual i j| := by
    intro i hi
    have problem : ¬∀ j ∈ windows, 0 < actual i j := fun ok => fail ⟨i, hi, ok⟩
    obtain ⟨j, hj⟩ := not_forall.mp problem
    have hmem : j ∈ windows := by
      by_contra hnot
      exact hj (fun hj' => (hnot hj').elim)
    have hbad : actual i j ≤ 0 := le_of_not_gt (fun hpos => hj (fun _ => hpos))
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => |ideal i t - actual i t|)
      (fun _ _ => abs_nonneg _) hmem)
    exact le_trans (by linarith [lower i hi j hmem] : c ≤ ideal i j-actual i j) (le_abs_self _)
  have bound := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at bound
  exact (not_lt_of_ge bound) small

theorem invariant_rank (k K x y : ℝ)
    (hk : 0 < k) (hy : y < x^2)
    (ineq : k^2*x^2 ≤ k*(K+(k-K)*y)) :
    k ≤ K*((1-y)/(x^2-y)) := by
  have hden : 0 < x^2-y := sub_pos.mpr hy
  rw [← mul_div_assoc, le_div_iff₀ hden]
  apply le_of_mul_le_mul_left _ hk
  nlinarith

theorem spectral_window (g m b : ℝ) (h1 : 4*m < g)
    (h2 : b = (2*m+g/2)/2) :
    2*m < b ∧ 2*b < g := by constructor <;> linarith

theorem fourfold_threshold (m g : ℝ)
    (missing : ∀ b : ℝ, 2*m < b → 2*b < g → False) :
    g/4 ≤ m := by
  by_contra h
  obtain ⟨h₁,h₂⟩ := spectral_window g m _ (by linarith) rfl
  exact missing _ h₁ h₂

#print axioms heat_loss
#print axioms forward_steps
#print axioms thermal_difference
#print axioms interval_total_variation
#print axioms finite_orbit_bound
#print axioms common_momentum
#print axioms invariant_rank
#print axioms spectral_window
#print axioms fourfold_threshold

end PeriodicRank
