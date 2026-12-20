import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Small thermal energy differences and the vacuum threshold.
This file verifies scalar steps. The Schatten interpolation bound, phase
matching, joint spectral projections and the charge law are analytic inputs.
-/
noncomputable section
namespace ThermalEdges
open Finset Real Filter Topology

/-- Moving an empty pad from the output to the input of a filtered transition. -/
theorem heat_shift (x y b L : ℝ) :
    exp (2*b*(x-y)) * exp (-2*b*x - 2*(L-b)*y) = exp (-2*L*y) := by
  rw [← exp_add]
  congr 1
  ring

/-- A compact interval in the positive differences costs a fixed factor. -/
theorem signed_window {ι : Type*} [Fintype ι] (x y w f g : ι → ℝ)
    {b d A : ℝ} (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i)
    (cut : ∀ i, f i ≠ 0 → x i - y i ≤ d) (cmp : ∀ i, (f i)^2 ≤ A^2*(g i)^2) :
    (∑ i, w i * exp (2*b*(x i - y i)) * (f i)^2) ≤
      exp (2*b*d) * A^2 * ∑ i, w i * (g i)^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : f i = 0
  · rw [hi, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
    exact mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg A))
      (mul_nonneg (hw i) (sq_nonneg _))
  have hx := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cut i hi)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb))
  calc
    _ ≤ w i * exp (2*b*d) * (A^2 * (g i)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (hw i)) (cmp i)
        (sq_nonneg _) (mul_nonneg (hw i) (exp_pos _).le)
    _ = _ := by ring

/-- Reciprocal exponent accounting, first for interpolation, then the full trace. -/
theorem reciprocal {P w u d L : ℝ} (hP : 0 < P) (hp : 0 < P/2-w) :
    (1-u/(P/2-w))*(w/P) + (u/(P/2-w))/2 = (w+u)/P ∧
    (w+u)/P + d/P + L/P + (P/2-u-w-d-L)/P = 1/2 := by
  constructor
  · have step (t : ℝ) :
        (1-t)*(w/P) + t/2 = (w+t*(P/2-w))/P := by
      field_simp [hP.ne']
      ring
    rw [step, div_mul_cancel₀ u hp.ne']
  · field_simp [hP.ne']
    ring

/-- Each fixed heat length gets a factor two from the half-period. -/
theorem thermal_rate {P w u a : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (hb : 0 < P/2-w) :
    exp ((-a*P)*(u/(P/2-w))) ≤ exp (-2*a*u) := by
  rw [exp_le_exp, ← mul_div_assoc, div_le_iff₀ hb]
  nlinarith [mul_nonneg (mul_nonneg ha hw) hu]

/-- Uniform estimates for all integer heat lengths exclude even a tiny
positive average on a strictly lower interval. -/
theorem no_window {a b c C : ℝ} (h : b < a) (hc : 0 ≤ c)
    (hs : ∀ n : ℕ, c * exp (-2*b*n) ≤ C * exp (-2*a*n)) : c = 0 := by
  by_contra hn
  have cp : 0 < c := lt_of_le_of_ne hc (Ne.symm hn)
  have hp : 0 < 2*c*(a-b) := mul_pos (mul_pos (by norm_num) cp) (sub_pos.mpr h)
  obtain ⟨n,hn'⟩ := exists_nat_gt (C / (2*c*(a-b)))
  have hh := (div_lt_iff₀ hp).mp hn'
  have ht := mul_le_mul_of_nonneg_right (hs n) (exp_pos (2*a*n)).le
  rw [mul_assoc, ← exp_add, mul_assoc C, ← exp_add, show -2*a*n+2*a*n=0 by ring,
    exp_zero, mul_one] at ht
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-2*b*n+2*a*n)) hc
  nlinarith

/-- Pulling back one boost distinguishes distinct momenta at equal energy. -/
theorem separate (x y e v : ℝ) (hne : x ≠ y) (hv : v ≠ 0) :
    e + v*x ≠ e + v*y := by
  intro he
  exact hne (mul_left_cancel₀ hv (add_left_cancel he))

/-- If the compressed point is invariant under the translations, charge
convergence forbids any nonzero diagonal value. -/
theorem cubic {d C : ℝ} (hd : 0 ≤ d)
    (h : ∀ᶠ R : ℝ in atTop, R^3*d ≤ C) : d = 0 := by
  by_contra hn
  have dp : 0 < d := lt_of_le_of_ne hd (Ne.symm hn)
  obtain ⟨R,hR,h1,h2⟩ := (h.and ((eventually_ge_atTop (1:ℝ)).and
    (eventually_gt_atTop (C/d)))).exists
  have ht := (div_lt_iff₀ dp).mp h2
  have hsq : 1 ≤ R^2 := by nlinarith
  have hr : R ≤ R^3 := by nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ R)]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hr hd).trans hR)) ht

/-- Multiplying a bound tending to zero by a converging normalization cannot
yield a nonzero fixed-period ratio limit. -/
theorem residual (v u : ℕ → ℝ) (q : ℝ)
    (hp : Tendsto u atTop (𝓝 0)) (hl : Tendsto v atTop (𝓝 q))
    (hs : ∀ᶠ n in atTop, v n ≤ u n) : q ≤ 0 :=
  le_of_tendsto_of_tendsto hl hp hs

#print axioms heat_shift
#print axioms signed_window
#print axioms reciprocal
#print axioms thermal_rate
#print axioms no_window
#print axioms separate
#print axioms cubic
#print axioms residual
end ThermalEdges
