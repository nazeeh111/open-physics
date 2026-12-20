
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite transfer calculations in the winding and bounded probe papers.
The estimates are downstream of the conditional path laws and localization.
All time variables in the exponential lower bound are in physical units.
-/
noncomputable section
namespace PairedPredictions
open Finset Filter
open scoped Topology

/-- Unnormalized response of one transfer pair at two consecutive differences.
This stays nonnegative even for negative differences of the two energies. -/
theorem second_difference (z : ℝ) (k : ℕ) :
    z^(2*k) - 2*z^(2*k+1) + z^(2*k+2) = (z^k*(1-z))^2 := by ring

theorem second_nonneg (z : ℝ) (k : ℕ) :
    0 ≤ z^(2*k) - 2*z^(2*k+1) + z^(2*k+2) := by
  rw [second_difference]
  exact sq_nonneg _

theorem window_lower {a b E τ : ℝ} (ha : 0 < a) (hE : a ≤ E)
    (hb : E ≤ b) (ht : 0 < τ) (k : ℕ) :
    Real.exp (-2*(k : ℝ)*τ*b)*(1-Real.exp (-τ*a))^2 ≤
      Real.exp (-2*(k : ℝ)*τ*E)*(1-Real.exp (-τ*E))^2 := by
  have h1 : 0 ≤ 1 - Real.exp (-τ*a) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by nlinarith))
  have h2 : 1 - Real.exp (-τ*a) ≤ 1-Real.exp (-τ*E) := by
    exact sub_le_sub_left (Real.exp_monotone (mul_le_mul_of_nonpos_left hE (by linarith))) _
  refine mul_le_mul (Real.exp_monotone ?_) (pow_le_pow_left₀ h1 h2 2) (sq_nonneg _) (Real.exp_pos _).le
  exact mul_le_mul_of_nonpos_left hb (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht.le])

/-- Errors of the three readings cost at most four times the common error. -/
theorem perturbation {x y z a b c ε : ℝ} (hx : |x-a| ≤ ε) (hy : |y-b| ≤ ε)
    (hz : |z-c| ≤ ε) : |(x-2*y+z)-(a-2*b+c)| ≤ 4*ε := by
  obtain ⟨u,v⟩ := abs_le.mp hx
  obtain ⟨w,r⟩ := abs_le.mp hy
  obtain ⟨s,t⟩ := abs_le.mp hz
  rw [abs_le]
  constructor <;> linarith

/-- K here is the entire rescaling at this order. The bound costs the
coefficient at the actual lag, without uniformity in the number of fields. -/
theorem scaled_positive {K x y ε a : ℝ} (h : |K*x-y| ≤ ε) (ha : a ≤ y)
    (he : 2*ε ≤ a) : a/2 ≤ K*x := by
  linarith [(abs_le.mp h).1]

/-- Pointwise part of replacing a product by localized observations.
The variables represent conditional products at each successive stage. -/
theorem telescope (A G : ℕ → ℝ) (n : ℕ) (h : A n = 1) :
    A 0 - ∏ i ∈ range n, G i =
      ∑ r ∈ range n, (∏ i ∈ range r, G i)*(A r-G r*A (r+1)) := by
  let V := fun r : ℕ => (∏ i ∈ range r, G i)*A r
  have hv (r : ℕ) : (∏ i ∈ range r, G i)*(A r-G r*A (r+1)) = V r - V (r+1) := by
    dsimp only [V]
    rw [prod_range_succ]
    ring
  simp_rw [hv, Finset.sum_range_sub']
  simp [V,h]

/-- A short spin bridge given both endpoints. -/
theorem binary_prediction {x y r : ℝ} (hx : x^2=1) (hy : y^2=1) :
    (1+r^2)*((1+r*x)*(1+r*y)-(1-r*x)*(1-r*y)) =
    r*(x+y)*((1+r*x)*(1+r*y)+(1-r*x)*(1-r*y)) := by
  linear_combination -2*r^3*y*hx - 2*r^3*x*hy

/-- Variance left after adding the two adjacent spin observations. -/
theorem anchor_gain {x t : ℝ} (hx : 0 ≤ x) :
    2*x/(1+x) - 2*(x*t^2)/(1+x*t^2) =
    2*x*(1-t^2)/((1+x)*(1+x*t^2)) := by
  have h : 0 < 1+x*t^2 := by positivity
  field_simp
  ring

/-- Summing squared changes over a moving duplicate, with s the minimum
one-coordinate stay probability. -/
theorem shift_cost {g s n V D Q J : ℝ} (hs : 0 < s)
     (hp : 2*g*V ≤ J) (ht : J ≤ n^2*Q) (hc : s*Q ≤ 4*n^2*D)
    : g*s*V ≤ 2*n^4*D := by
  linarith only [mul_le_mul_of_nonneg_left (hp.trans ht) hs.le,
    mul_le_mul_of_nonneg_left hc (sq_nonneg n)]

/-- A coefficient bound for an approximate invariant tested by a normalized
finite polynomial. Here all scalar products are already taken. -/
theorem approximation (m : ℕ) (p a : ℕ → ℝ) (s e B : ℝ)
    (hn : ∑ j ∈ range m, p j = 1) (he : 0 ≤ e)
    (ha : ∀ j ∈ range m, |a j - s| ≤ e)
    (hb : ∑ j ∈ range m, |p j| ≤ B) :
    |(∑ j ∈ range m, p j*a j) - s| ≤ B*e := by
  have h1 : (∑ j ∈ range m, p j*s) = s := by rw [← sum_mul,hn,one_mul]
  have h2 : (∑ j ∈ range m, p j*a j) - s = ∑ j ∈ range m, p j*(a j-s) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,h1]
  rw [h2]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range m, |p j| * e := Finset.sum_le_sum fun j hj => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ha j hj) (abs_nonneg _)
    _ = (∑ j ∈ range m, |p j|)*e := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hb he

#print axioms second_difference
#print axioms second_nonneg
#print axioms window_lower
#print axioms perturbation
#print axioms scaled_positive
#print axioms telescope
#print axioms binary_prediction
#print axioms anchor_gain
#print axioms shift_cost
#print axioms approximation
end PairedPredictions
