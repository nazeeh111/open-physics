import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebra of the mixed quadratic form, the real radial projection and the
uniform charge budget. The analytic input to the last theorem consists of
the vertex path bounds and the two global variational comparisons.
-/
namespace ChargedStars

open Finset
open scoped BigOperators

variable {I : Type*}

theorem velocity_interpolation (a b e c k θ : ℝ)
    (lo : -1 ≤ θ) (hi : θ ≤ 1)
    (pos : e + c*k ≤ a + b) (neg : e + c*k ≤ a - b) :
    e + c*k ≤ a + θ*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr pos) (show 0 ≤ 1 + θ by linarith),
    mul_nonneg (sub_nonneg.mpr neg) (sub_nonneg.mpr hi)]

theorem mixed_square (s : Finset I) (a b : I → ℝ) :
    (∑ i ∈ s, (a i - b i)^2)/2 =
      (∑ i ∈ s, ((a i)^2 + (b i)^2))/2 - ∑ i ∈ s, a i * b i := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← sub_div]
  rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A real fiber projection retains the full mass of the projected derivative. -/
theorem real_projection (s : Finset I) (x y : I → ℝ)
    (unit : (∑ i ∈ s, (x i)^2) = 1) (c : ℝ)
    (pairing : (∑ i ∈ s, x i * y i) = c) :
    (∑ i ∈ s, (y i - c * x i)^2) + c^2 = ∑ i ∈ s, (y i)^2 := by
  have term (i : I) : (y i - c * x i)^2 =
      (y i)^2 - 2*c*(x i*y i) + c^2*(x i)^2 := by ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, unit, pairing]
  ring

theorem casimir_defect (s : Finset I) (a b c : I → ℝ) (k t : ℝ)
    (h₁ : ∑ i ∈ s, a i = k*t) (h₂ : ∑ i ∈ s, b i = k*t)
    (h₃ : ∑ i ∈ s, c i = k*t) (hk : 0 < k) (ht : 0 < t) :
    ∃ i ∈ s, 0 < a i + b i - c i := by
  by_contra h
  have hn : ∀ i ∈ s, a i + b i - c i ≤ 0 := by
    intro i hi
    exact le_of_not_gt fun hx => h ⟨i, hi, hx⟩
  have bound := Finset.sum_nonpos hn
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂, h₃] at bound
  linarith [mul_pos hk ht]

theorem control_distance (a y z : ℝ)
    (dist : 0 ≤ a) (mass : 0 ≤ y) (hit : z ≤ y/2)
    (variation : y - z ≤ a) :
    y^2 ≤ 4*a^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 2*a-y by linarith)
    (show 0 ≤ 2*a+y by linarith)]

/-- Uniform displacement normalization avoids losing the small Casimir modes. -/
theorem terminal_rotation (c d b u u₀ l t : ℝ)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hu : 0 < u₀)
    (lower : u₀ ≤ u) (disp : c*u ≤ t) (cost : t ≤ d*b + u*l) :
    c ≤ l + d/u₀*b := by
  have hp : 0 < u := lt_of_lt_of_le hu lower
  have hle : (c - l) * u₀ ≤ d*b := by
    by_cases h : 0 ≤ c-l
    · nlinarith [mul_le_mul_of_nonneg_left lower h]
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hu.le)
        (mul_nonneg hd hb)
  rw [add_comm l, ← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ hu]
  exact hle

theorem global_budget (s : Finset I) (p q : I → ℝ) (C D δ : ℝ)
    (hs : ∀ i ∈ s, (1:ℝ) ≤ p i + C*q i)
    (hc : 0 ≤ C)
    (hp : ∑ i ∈ s, p i ≤ ((s.card : ℝ) + δ)/2)
    (hq : ∑ i ∈ s, q i ≤ D*δ) :
    (s.card : ℝ) ≤ (1 + 2*C*D)*δ := by
  have h := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  nlinarith [mul_le_mul_of_nonneg_left hq hc]

theorem charge_floor (s : Finset I) (p q : I → ℝ) (C D E E₀ : ℝ)
    (hs : ∀ i ∈ s, (1:ℝ) ≤ p i + C*q i)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hp : ∑ i ∈ s, p i ≤ ((s.card : ℝ) + (E-E₀))/2)
    (hq : ∑ i ∈ s, q i ≤ D*(E-E₀)) :
    E₀ + (s.card : ℝ)/(1 + 2*C*D) ≤ E := by
  have h := global_budget s p q C D (E-E₀) hs hc hp hq
  have ht : 0 < 1 + 2*C*D := by positivity
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ ht, mul_comm (E-E₀)]
  exact h

#print axioms velocity_interpolation
#print axioms mixed_square
#print axioms real_projection
#print axioms casimir_defect
#print axioms control_distance
#print axioms terminal_rotation
#print axioms global_budget
#print axioms charge_floor

end ChargedStars
