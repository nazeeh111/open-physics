import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite inequalities for random Fourier probes. The cap and projection
lemmas take scalar consequences of orthogonality as inputs. The volume
recursion starts with the exterior-product extension inequality. No
continuum matching, eigenvalue asymptotic or Yang--Mills estimate is
assumed as an axiom or established by this module.
-/

namespace TransitionRanks
open Finset

variable {ι : Type*}

theorem cap_sum (S : Finset ι) (m : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ S, m i ≤ b) :
    ∑ i ∈ S, m i ≤ (S.card : ℝ) * b := by
  simpa using (sum_le_sum h : ∑ i ∈ S, m i ≤ ∑ _i ∈ S, b)

/-- A rank-r projection removes at most r times the largest atom,
    given diagonal projection entries and their Bessel bound. -/
theorem projection_loss (S : Finset ι) (mass diag : ι → ℝ)
    (b r : ℝ) (hb : 0 ≤ b)
    (cap : ∀ i ∈ S, mass i ≤ b) (h : ∀ i ∈ S, 0 ≤ diag i)
    (tr : ∑ i ∈ S, diag i ≤ r) :
    ∑ i ∈ S, mass i * diag i ≤ b*r := by
  calc
    _ ≤ ∑ i ∈ S, b * diag i :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (cap i hi) (h i hi))
    _ = b * ∑ i ∈ S, diag i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left tr hb

theorem low_surplus (s ρ η p e : ℝ) (hs : ρ+2*η ≤ s)
    (hp : p ≤ η/2) (he : e ≤ η/2) :
    ρ+η ≤ s-p-e := by linarith

theorem residual_norm (u w e r δ : ℝ) (hu : r+δ ≤ u)
    (herr : e ≤ r) (htriangle : u ≤ w + e) :
    δ ≤ w := by linarith

theorem many_columns (S : Finset ι) (m : ι → ℝ)
    (b δ : ℝ) (h : (S.card:ℝ)*b < δ)
    (ht : δ ≤ ∑ i ∈ S, m i) :
    ∃ i ∈ S, b < m i := by
  by_contra ha
  have hw : ∀ i ∈ S, m i ≤ b := by
    intro i hi
    exact le_of_not_gt (fun hm => ha ⟨i,hi,hm⟩)
  exact (not_le_of_gt h) (ht.trans (cap_sum S m b hw))

theorem extension_sum (S : Finset ι) (a b : ι → ℝ)
    (c q : ℝ) (hc : 0 ≤ c)
    (ha : ∀ i ∈ S, c ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hs : q ≤ ∑ i ∈ S, b i) :
    c*q ≤ ∑ i ∈ S, a i*b i := by
  refine le_trans (mul_le_mul_of_nonneg_left hs hc) ?_
  rw [mul_sum]
  exact sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_right (ha i hi) (hb i hi))

/-- Factorial cost in the determinant after summing over ordered
    extensions of each nonzero Gram volume. -/
theorem volume (e : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (e0 : 1 ≤ e 0)
    (step : ∀ j : ℕ, c * e j ≤ ((j:ℝ)+1) * e (j+1))
    (n : ℕ) : c^n ≤ (n.factorial:ℝ)*e n := by
  induction n with
  | zero => simpa using e0
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((n.factorial:ℝ)*e n)*c := mul_le_mul_of_nonneg_right ih hc
      _ = (n.factorial:ℝ)*(c*e n) := by ring
      _ ≤ (n.factorial:ℝ)*(((n:ℝ)+1)*e (n+1)) :=
        mul_le_mul_of_nonneg_left (step n) (by positivity)
      _ = _ := by ring

theorem last_ratio (en ep N c : ℝ) (hN : 0 < N)
    (h : c * ep ≤ N * en) (hp : 0 < ep) (hc : 0 < c) :
    c/(2*N)*ep < en := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2*N)]
  nlinarith [mul_pos hc hp]

theorem log_cost (d p m bound : ℝ)
    (hd : -bound ≤ d) (hp : p ≤ bound) (he : d = p-m) :
    m ≤ 2*bound := by linarith

/-- Converts a bound for the sum of negative logarithms into a bound
    for the negative logarithm at a retained order statistic. -/
theorem log_order (S : Finset ι) (cost : ι → ℝ)
    (a C : ℝ) (ha : ∀ i ∈ S, a ≤ cost i)
    (hs : ∑ i ∈ S, cost i ≤ C) :
    (S.card:ℝ)*a ≤ C := by
  have h : ∑ _i ∈ S, a ≤ ∑ i ∈ S, cost i := sum_le_sum ha
  simpa using h.trans hs

theorem markov_step (p t a k : ℝ)
    (ht : 0 < t) (ha : 0 < a) (h : t*a*p ≤ k) :
    p ≤ k/(t*a) := by
  rw [le_div_iff₀ (mul_pos ht ha)]
  simpa only [mul_comm p] using h

theorem triangular_change (eigenLow eigenHigh scale N d : ℝ)
    (hs : 0 ≤ scale)
    (h : eigenLow ≤ scale*eigenHigh) (h₁ : eigenHigh ≤ d*N) :
    eigenLow ≤ scale*d*N := by
  exact h.trans ((mul_le_mul_of_nonneg_left h₁ hs).trans_eq (mul_assoc _ _ _).symm)

theorem graph_loss (r c ε ρ : ℝ) (hr : 0 ≤ r)
    (h : r ≤ c+ε) (hc : (c+ε)^2 ≤ ρ) :
    r^2 ≤ ρ := by nlinarith

theorem perturbation (t b e s : ℝ) (ht : b ≤ t) (he : e ≤ b/2)
    (hs : t ≤ s+e) : b/2 ≤ s := by linarith

theorem common_rate (a g r : ℝ) (h : r ≤ a+g)
    (h₁ : a < r) : 0 < g := by linarith

theorem mass_bound (b δ m E : ℝ) (hb : 0 ≤ b)
    (hδ : 0 < δ) (h : δ ≤ E-b) (he : E^2=b^2+m^2) :
    δ^2 + 2*b*δ ≤ m^2 := by
  have hx : 0 ≤ b+δ := by linarith
  have hy : b+δ ≤ E := by linarith
  nlinarith [mul_self_le_mul_self hx hy]

#print axioms cap_sum
#print axioms projection_loss
#print axioms low_surplus
#print axioms residual_norm
#print axioms many_columns
#print axioms extension_sum
#print axioms volume
#print axioms last_ratio
#print axioms log_cost
#print axioms log_order
#print axioms markov_step
#print axioms triangular_change
#print axioms graph_loss
#print axioms perturbation
#print axioms common_rate
#print axioms mass_bound

end TransitionRanks
