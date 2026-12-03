import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite probability laws and the variance of a residual against a score. -/
namespace WardVariance
open scoped BigOperators

structure Law (X : Type*) [Fintype X] where
  weight : X → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  mass : ∑ x, weight x = 1

variable {X : Type*} [Fintype X]

def mean (P : Law X) (Y : X → ℝ) : ℝ := ∑ x, P.weight x * Y x

def covariance (P : Law X) (Y J : X → ℝ) : ℝ :=
  ∑ x, P.weight x * ((Y x - mean P Y) * (J x - mean P J))

def variance (P : Law X) (Y : X → ℝ) : ℝ := covariance P Y Y

theorem variance_nonnegative (P : Law X) (Y : X → ℝ) : 0 ≤ variance P Y := by
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (P.nonneg x) (mul_self_nonneg _))

/-- Expanding the actual centered second moment for an arbitrary coefficient. -/
theorem variance_residual (P : Law X) (Y J : X → ℝ) (a : ℝ) :
    variance P (fun x => Y x - a * J x) =
      variance P Y - 2 * a * covariance P Y J + a ^ 2 * variance P J := by
  have hm : mean P (fun x => Y x - a * J x) = mean P Y - a * mean P J := by
    simp only [mean, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp only [variance, covariance, hm, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- At the half-coefficient Ward equality the full quadratic excess is
the squared coefficient displacement times the score variance. -/
theorem optimal_half (P : Law X) (Y J : X → ℝ)
    (ward : 2 * covariance P Y J = variance P J) (a : ℝ) :
    variance P (fun x => Y x - a * J x) =
      variance P (fun x => Y x - (1 / 2 : ℝ) * J x) +
        (a - 1 / 2) ^ 2 * variance P J := by
  rw [variance_residual, variance_residual, ← ward]
  ring

/-- One-sided errors suffice for a small half-coefficient residual. The
reference value v can vary with the system or cutoff. -/
theorem half_defect (P : Law X) (Y J : X → ℝ) (v eY eJ eCov : ℝ)
    (hy : variance P Y ≤ v + eY)
    (hj : variance P J ≤ 4 * v + eJ)
    (hc : 2 * v - eCov ≤ covariance P Y J) :
    variance P (fun x => Y x - (1 / 2 : ℝ) * J x) ≤ eY + eCov + eJ / 4 := by
  rw [variance_residual]
  linarith

/-- A sequence of possibly different finite probability spaces can attain
the reference moments d/2, 2d and d asymptotically. Its half-score residual
then converges to zero in variance. Taking d=9 gives 9/2, 18 and 9. -/
theorem half_residual_limit {S : ℕ → Type*} [∀ n, Fintype (S n)]
    (P : (n : ℕ) → Law (S n)) (Y J : (n : ℕ) → S n → ℝ) (d : ℝ)
    (hy : Filter.Tendsto (fun n => variance (P n) (Y n)) Filter.atTop (nhds (d / 2)))
    (hj : Filter.Tendsto (fun n => variance (P n) (J n)) Filter.atTop (nhds (2 * d)))
    (hc : Filter.Tendsto (fun n => covariance (P n) (Y n) (J n)) Filter.atTop (nhds d)) :
    Filter.Tendsto (fun n => variance (P n) (fun x => Y n x - (1 / 2 : ℝ) * J n x))
      Filter.atTop (nhds 0) := by
  have quarter : Filter.Tendsto (fun _ : ℕ => (1 / 4 : ℝ)) Filter.atTop (nhds (1 / 4)) :=
    tendsto_const_nhds
  have h := (hy.sub hc).add (quarter.mul hj)
  have rewrite_residual (n : ℕ) : variance (P n) (fun x => Y n x - (1 / 2 : ℝ) * J n x) =
      variance (P n) (Y n) - covariance (P n) (Y n) (J n) + (1 / 4 : ℝ) * variance (P n) (J n) := by
    rw [variance_residual]
    ring
  simp_rw [rewrite_residual]
  convert h using 1
  congr 1
  ring

#print axioms variance_nonnegative
#print axioms variance_residual
#print axioms optimal_half
#print axioms half_defect
#print axioms half_residual_limit
end WardVariance
