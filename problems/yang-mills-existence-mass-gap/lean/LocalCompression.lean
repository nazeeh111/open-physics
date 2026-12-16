import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Finite calculations in Local observables on low Wilson transfer levels.
This file does not formalize the group measures, transfer operator,
Gaussian conditional comparison or regulator limits.
-/
namespace LocalCompression

/-- Edge test in the interior difference estimate. -/
theorem cutoffEdge (x y a b : ℝ) :
    (x-y)*(a^2*x-b^2*y) = (a*x-b*y)^2-x*y*(a-b)^2 := by
  ring

/-- First free normal row. The boundary tangential divergence vanishes. -/
theorem firstNormalRow (horizontal first second left right : ℝ) (h : left=0) :
    (horizontal + left - right) + (first-second+right)
      = horizontal + (first-second) := by
  rw [h]
  ring

/-- Last free normal row has the same cancellation with the other end. -/
theorem lastNormalRow (horizontal previous last left right : ℝ) (h : right=0) :
    (horizontal + left - right) - (previous-last+left)
      = horizontal + (last-previous) := by
  rw [h]
  ring

/-- Omitting the boundary divergence hypothesis leaves precisely its residual. -/
theorem residualRow (horizontal first second left right : ℝ) :
    ((horizontal + left - right) + (first-second+right))
      - (horizontal + (first-second)) = left := by
  ring

section Finite
variable {ι : Type*} (s : Finset ι)

/-- Removing the first-order term when its rotation average is zero. -/
theorem zeroLinearAverage (a b p : ι → ℝ) (hp : ∑ i ∈ s, p i = 1)
    (hz : ∑ i ∈ s, p i * b i = 0) :
    (∑ i ∈ s, p i * (a i - 1 - b i)) = (∑ i ∈ s, p i * a i) - 1 := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp, hz, sub_zero]

/-- One-sided expectation comparison for a likelihood ratio on a restricted set.
Apply to the two signs for real tests. No normalization of q is required. -/
theorem expectationShift (p q f : ι → ℝ) (δ : ℝ) (hd : 0 < δ)
    (hq : ∀ i ∈ s, 0 < q i)
    (hvar : ∑ i ∈ s, q i * (f i)^2 ≤ 1)
    (hdiv : ∑ i ∈ s, (p i - q i)^2 / q i ≤ δ^2) :
    (∑ i ∈ s, f i * (p i - q i)) ≤ δ := by
  have step : ∀ i ∈ s, 2*δ * (f i * (p i-q i)) ≤
      δ^2 * (q i * (f i)^2) + (p i-q i)^2 / q i := by
    intro i hi
    rw [add_comm (δ^2 * (q i * (f i)^2)), ← sub_le_iff_le_add, le_div_iff₀ (hq i hi)]
    nlinarith [sq_nonneg (δ*q i*f i-(p i-q i))]
  have hs := Finset.sum_le_sum step
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have h := mul_le_mul_of_nonneg_left hvar (sq_nonneg δ)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * δ by positivity)
  nlinarith

/-- Restrict nonnegative spectral weights by an energy-difference cutoff. -/
theorem thermalRestriction (d w : ι → ℝ) (t E : ℝ)
    (ht : 0 ≤ t) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, if d i ≤ E then w i else 0) ≤
      Real.exp (t*E) * ∑ i ∈ s, Real.exp (-(t*d i)) * w i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← mul_assoc, ← Real.exp_add]
  split
  next h =>
    have he : 1 ≤ Real.exp (t*E + -(t*d i)) := by
      apply Real.one_le_exp_iff.mpr
      linarith [mul_le_mul_of_nonneg_left h ht]
    exact le_mul_of_one_le_left (hw i hi) he
  next => exact mul_nonneg (Real.exp_pos _).le (hw i hi)

/-- Bounds the weight on a spectral interval from the two-step integral. -/
theorem twoSteps (d w : ι → ℝ) (E : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, if d i ≤ E then w i else 0) ≤
      Real.exp (2*E) * ∑ i ∈ s, Real.exp (-d i)^2 * w i := by
  have h := thermalRestriction s d w 2 E (by norm_num) hw
  have ex (i : ι) : Real.exp (-(2*d i)) = Real.exp (-d i)^2 := by
    rw [show -(2*d i) = -d i + -d i by ring, Real.exp_add, sq]
  simpa only [ex] using h

end Finite

/-- All powers are expressed in units of 1/32 in the length variable. -/
theorem powers :
    (4*32 + 3*2 + 15*32 - 24*32 : ℤ) < -4*32 ∧
    (3*2 - 24 : ℤ) < -16 ∧
    (2*(3*2-24) : ℤ) < -32 ∧
    (6*2+2 : ℤ) < 16 ∧ (16 : ℤ) < 6*3+2 := by
  norm_num


section Joint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Subtracting independent local curl projections leaves the adjacent
off-diagonal covariance unchanged. -/
theorem residualCovariance (x y a b : V)
    (hx : inner (𝕜 := ℝ) x b = 0) (hy : inner (𝕜 := ℝ) a y = 0)
    (hab : inner (𝕜 := ℝ) a b = 0) :
    inner (𝕜 := ℝ) (x-a) (y-b) = inner (𝕜 := ℝ) x y := by
  simp only [inner_sub_left, inner_sub_right, hx, hy, hab, sub_zero]

/-- Diagonal decomposition for a homogeneous curl and its residual. -/
theorem residualDiagonal (x a : V)
    (hx : inner (𝕜 := ℝ) (x-a) a = 0) (hy : inner (𝕜 := ℝ) a (x-a) = 0) :
    inner (𝕜 := ℝ) (x-a) (x-a) + inner (𝕜 := ℝ) a a = inner (𝕜 := ℝ) x x := by
  rw [inner_sub_left] at hx
  rw [inner_sub_right] at hy
  simp only [inner_sub_left, inner_sub_right]
  linarith

/-- A uniform collection of local bounds gives the joint covariance norm
with just the overlap of the restricted face sets. -/
theorem overlapEstimate {I J : Type*} (s : Finset I) (t : Finset J)
    (localCost : I → ℝ) (cost : I → J → ℝ) (total : J → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ i ∈ s, localCost i ≤ c * ∑ j ∈ t, cost i j)
    (ha : ∀ j ∈ t, (∑ i ∈ s, cost i j) ≤ 2 * total j) :
    (∑ i ∈ s, localCost i) ≤ c * (2 * ∑ j ∈ t, total j) := by
  have h := Finset.sum_le_sum hb
  rw [← Finset.mul_sum, Finset.sum_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum ha) hc)

end Joint

/-- Pairing the negative and positive energy differences for a real test. -/
theorem mirrorLag (T h x : ℝ) (hx : 0 ≤ x) (hT : 2*h ≤ T) :
    Real.exp (-(T*x)) * Real.exp (h*x) ≤ Real.exp (-(h*x)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hT hx]

/-- Splitting the Laplace transform at the energy threshold. -/
theorem lagSplit (w h x E : ℝ) (hw : 0 ≤ w) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    w * Real.exp (-(h*x)) ≤ (if x ≤ E then w else 0) +
      Real.exp (-(h*E)/2) * (w * Real.exp (-(h*x)/2)) := by
  split
  next _ =>
    have hx' : Real.exp (-(h*x)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (mul_nonneg hh hx)
    have hr : 0 ≤ Real.exp (-(h*E)/2) * (w * Real.exp (-(h*x)/2)) := by positivity
    exact (mul_le_of_le_one_right hw hx').trans (le_add_of_nonneg_right hr)
  next hn =>
    rw [zero_add, mul_left_comm _ w _, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hw
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hn) hh]

/-- Margins in the adverse boundary and inner conditional chart estimates. -/
theorem sharpPowers :
    (31/2 : ℝ) - (9 + 6 + 1/16) = 7/16 ∧
    (4 + 3*57 - 240 : ℤ) < -10 ∧
    (19 + 3/10 - 24 : ℝ) < -4 ∧
    (10*(-1+31/40) : ℝ) = -9/4 := by
  norm_num


end LocalCompression

#print axioms LocalCompression.cutoffEdge
#print axioms LocalCompression.firstNormalRow
#print axioms LocalCompression.lastNormalRow
#print axioms LocalCompression.residualRow
#print axioms LocalCompression.zeroLinearAverage
#print axioms LocalCompression.expectationShift
#print axioms LocalCompression.thermalRestriction
#print axioms LocalCompression.twoSteps
#print axioms LocalCompression.powers
#print axioms LocalCompression.residualCovariance
#print axioms LocalCompression.residualDiagonal
#print axioms LocalCompression.overlapEstimate
#print axioms LocalCompression.mirrorLag
#print axioms LocalCompression.lagSplit
#print axioms LocalCompression.sharpPowers
