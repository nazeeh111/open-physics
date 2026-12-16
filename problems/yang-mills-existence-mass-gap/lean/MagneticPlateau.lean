import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
Finite moment estimates in "Low transfer levels and a classification of
fluxes on Wilson tori". The transfer systems, Fourier classification and
continuum assumptions are outside the scope of this file.
-/

namespace MagneticPlateau

/-- The linear combination of moments has vanishing first two derivatives. -/
theorem remainder (x : ℝ) :
    (x - 1) - 3/4*(x^2-1) + 1/8*(x^4-1) =
       (x-1)^3*(x+3)/8 := by ring

theorem deviation (x : ℝ) (hx : 0 ≤ x) :
    (x-1)^2 ≤ (x^2-1)^2 := by
  have aux := mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x^2+2*x by positivity)
  linarith only [aux]

theorem remainder_bound (x : ℝ) (hx : 0 ≤ x)
    (h : (x^2-1)^2 ≤ 1/1024) :
    |(x-1) - 3/4*(x^2-1) + 1/8*(x^4-1)| ≤ 1/48*(x^2-1)^2 := by
  have hm := deviation x hx
  have hab : |x-1| ≤ 1/32 := by
    by_contra! hn
    have h1 := pow_lt_pow_left₀ hn (by norm_num) (show 2 ≠ 0 by decide)
    rw [sq_abs] at h1
    linarith
  have hb : |x-1| *(x+3) ≤ 1/6 := by
    have hlt : x+3 ≤ 5 := by linarith [(abs_le.mp hab).2]
    have hmul := mul_le_mul hab hlt (by linarith) (by norm_num)
    linarith
  rw [remainder, abs_div, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ x+3 by linarith),
      abs_of_pos (show (0:ℝ) < 8 by norm_num), pow_succ, sq_abs]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (x-1)), hm]

variable {ι : Type*}

/-- Uniform finite contraction for the first moment from the second and fourth. -/
theorem contract (s : Finset ι) (x : ι → ℝ) (D : ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hD : D ≤ 1/3072)
    (h₂ : |∑ i ∈ s, ((x i)^2-1)| ≤ D)
    (h₄ : |∑ i ∈ s, ((x i)^4-1)| ≤ D) :
    |∑ i ∈ s, (x i-1)| ≤ 15/16*D := by
  have ha := abs_le.mp h₂
  have hb := abs_le.mp h₄
  have he : ∑ i ∈ s, ((x i)^2-1)^2 =
       (∑ i ∈ s, ((x i)^4-1)) - 2 * (∑ i ∈ s, ((x i)^2-1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hs : ∑ i ∈ s, ((x i)^2-1)^2 ≤ 3*D := by linarith
  have hi (i : ι) (h : i ∈ s) : ((x i)^2-1)^2 ≤ 1/1024 := by
    have hle : ((x i)^2-1)^2 ≤ ∑ j ∈ s, ((x j)^2-1)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ((x j)^2-1)) h
    linarith
  have hc := Finset.sum_le_sum
    (s := s) (fun i h => remainder_bound (x i) (hx i h) (hi i h))
  have hu := (Finset.abs_sum_le_sum_abs
    (fun i => (x i-1) - 3/4*((x i)^2-1) + 1/8*((x i)^4-1)) s).trans hc
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hu
  rw [abs_le] at hu ⊢
  constructor <;> linarith

/-- Concentration at zero and one from three approximately constant sums. -/
theorem three_powers (s : Finset ι) (x : ι → ℝ) (b D : ℝ)
    (h₁ : (∑ i ∈ s, x i) ≤ b+D)
    (h₂ : b-D ≤ ∑ i ∈ s, (x i)^2)
    (h₃ : (∑ i ∈ s, (x i)^3) ≤ b+D) :
    ∑ i ∈ s, x i * (x i-1)^2 ≤ 4*D := by
  have he : ∑ i ∈ s, x i * (x i-1)^2 =
       (∑ i ∈ s, (x i)^3) - 2*(∑ i ∈ s, (x i)^2) + ∑ i ∈ s, x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  linarith

/-- This estimate uses only the elementary cubic upper bound on 1-exp(-u). -/
theorem near_top (u z : ℝ) (hu : 0 ≤ u) (hsmall : u ≤ 1/10) (hz : z ≤ 1/2)
    (ha : 2*z*(1-z) ≤ u-u^2/2+u^3/6) :
    z/(1-z) ≤ 27/50*u := by
  have he : u-u^2/2+u^3/6 ≤ 2*(51*u/100)*(1-51*u/100) := by
    have hb : 0 ≤ u*(1/10-u) := mul_nonneg hu (by linarith)
    have hc : 0 ≤ u^2*(1/10-u) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith only [hb,hc,hu]
  have ht : z ≤ 51*u/100 := by
    by_contra! hn
    have hlt := mul_pos (sub_pos.mpr hn) (show 0 < 1-z-51*u/100 by linarith)
    linarith
  apply (div_le_iff₀ (show 0 < 1-z by linarith)).mpr
  linarith only [ht,hu,mul_le_mul_of_nonneg_left
    (show z ≤ 51/1000 by linarith) hu]

theorem activation_margin :
    2*(27/50:ℝ)^2*(54/25)^6 < 60 ∧
    (54/25:ℝ)^3*(1/128) < 1/10 := by norm_num

/-- Induction for the spatial and temporal doubling recursion. -/
theorem dyadic (u ε : ℕ → ℝ) (h : ℕ → ℝ)
    (positive : ∀ j, 0 ≤ u j)
    (seed : u 0 ≤ h 0)
    (cost : ∀ j, ε j ≤ 4*(h j)^2)
    (next : ∀ j, h (j+1) = 64*(h j)^2)
    (step : ∀ j, u (j+1) ≤ 60*(u j)^2+ε j) :
    ∀ j, u j ≤ h j := by
  intro j
  induction j with
  | zero => exact seed
  | succ j ih =>
    have hq := pow_le_pow_left₀ (positive j) ih 2
    linarith only [hq,cost j,next j,step j]

theorem spread {a b c d ε : ℝ} (hh : a ≤ 2*b + ε) :
    2*a-c ≤ 2*(2*b-d)+(2*d-c)+2*ε := by linarith

/-- Normalization of the twist sum on the branch determined by two
unitary divisors h = a*b, d = a*c of q = a*b*c*k. -/
theorem branch (a b c k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    (a*c)^3/(b*k)^3 * b^12 * (a*b*c*k)^3 / (a*b)^6 = (b*c)^6 := by
  field_simp
  ring

#print axioms remainder
#print axioms deviation
#print axioms remainder_bound
#print axioms contract
#print axioms three_powers
#print axioms near_top
#print axioms activation_margin
#print axioms dyadic
#print axioms spread
#print axioms branch
end MagneticPlateau
