import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic steps in the two positive integral formulas. The heat equation
and conditional stochastic integrals are supplied by the analytic proof. -/
namespace SeamPressure

/-- Equal observation at both ends turns off the bilinear coupling at s=β. -/
theorem kinetic_weight (β s m t y z : ℝ) :
    -β*m + β*t + (y+z) - (s/2)*(2*m+2*t) =
      -(β+s)*m+(β-s)*t+y+z := by
  ring

/-- Gram identity for one differential of a normalized vector. -/
theorem gram {V : Type*} (i : Finset V) (b v : V → ℝ)
    (h : ℝ) (hn : h ≠ 0) (hs : ∑ k ∈ i, b k ^ 2 = h ^ 2) :
    let c := ∑ k ∈ i, v k * b k
    ∑ k ∈ i, (v k/h - b k*c/h^3)^2 =
      (∑ k ∈ i, v k ^ 2) / h^2 - c^2/h^4 := by
  dsimp only
  set c := ∑ k ∈ i, v k * b k
  have hx (k : V) :
      (v k/h - b k*c/h^3)^2 =
      (v k)^2/h^2 - (v k*b k)*(2*c/h^4) + b k^2 * (c^2/h^6) := by
    ring
  have hxsum :
      ∑ k ∈ i, (v k)^2 / h^2 = (∑ k ∈ i, (v k)^2) / h^2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [hx]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hxsum, ← Finset.sum_mul, ← Finset.sum_mul, hs]
  change (∑ k ∈ i, v k ^ 2) / h^2 - c * (2*c/h^4) + h^2 * (c^2/h^6) =
    (∑ k ∈ i, v k ^ 2) / h^2 - c^2/h^4
  field_simp
  ring

/-- Square-root differentiation in the backward heat equation. -/
theorem norm_derivative {h g t b du : ℝ} (hh : 0 < h)
    (hs : 2*h*g+t=b) (hj : b-t=h^2*du) :
    2*g=h*du := by
  apply mul_left_cancel₀ hh.ne'
  linarith only [hs,hj]

/-- The two pieces of the conditional observation score. -/
theorem odd_plus_cross (same cross : ℝ) :
    same + cross = (same - cross) + 2 * cross := by ring

/-- Integrated square of the remainder in the odd estimate. -/
theorem martingale_energy {W H I J Y : ℝ}
    (hr : H = W - 4*I + 4*J) (hy : Y = 2*I - 2*J) :
    H + 2*Y = W := by
  linarith

/-- Deficit identity for an arbitrary splitting u+2v=f. -/
theorem completion {W R Y U V X Z : ℝ} (he : R+2*Y=W)
    (hp : X+2*Z=W) :
    U + 2*V - W = (R-2*X+U)+2*(Y-2*Z+V) := by
  linarith

/-- The scalar weights minimize the split upper bound. -/
theorem minimizer {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) (h : u+2*v=1) :
    u^2*r + 2*v^2*(1-r) =
      r*(1-r)/(1+r) + 2*(1+r)*(v-r/(1+r))^2 := by
  have hp : 0 < 1+r := by linarith
  rw [show u = 1-2*v by linarith]
  field_simp
  ring

/-- Bound from the integrated martingale pairings, without an inverse
uniformly bounded in the number of modes. -/
theorem odd_bound {r W R Y : ℝ}
    (hw : 0 < W) (hr : 0 < r) (h1 : r < 1)
    (he : R + 2*Y = W)
    (ha : W^2 ≤ r*R) (hb : W^2 ≤ (1-r)*Y) :
    W ≤ r * (1-r) / (1+r) := by
  have hz := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1.le)
  have hv := mul_le_mul_of_nonneg_left hb hr.le
  have hs : (1+r)*W^2 ≤ r*(1-r)*W := by
    linarith only [hz,hv,congrArg (fun x : ℝ => r*(1-r)*x) he]
  apply (le_div_iff₀ (by linarith : (0:ℝ) < 1+r)).mpr
  apply le_of_mul_le_mul_left _ hw
  linarith only [hs]

/-- Scalar differential comparison, with equality possible in the
Gaussian pair problem. Here t² is the variance, a² the odd cost and
z² the cross cost. -/
theorem differential_bound {b : ℝ} (hb : 0 < b) (t a z : ℝ) :
    (2*t*z+a)^2 ≤ (t^2+b)*(4*z^2+a^2/b) := by
  have hz : 0 ≤ (t*a - 2*b*z)^2/b := by positivity
  have eq : (t^2+b)*(4*z^2+a^2/b) - (2*t*z+a)^2 =
      (t*a - 2*b*z)^2/b := by
    field_simp
    ring
  linarith only [hz,eq]

/-- At b=1/2 the integrated weight gives precisely the log ratio. -/
theorem sharp_budget {r Q W : ℝ} (hr : 0 < r) (h1 : r < 1)
    (hw : W < r*(1-r)/(1+r))
    (hi : Real.log (1 + 2*r/(1-r)) ≤ 4*Q + 2*W/(1-r)) :
    Real.log ((1+r)/(1-r)) - 2*r/(1+r) < 4*Q := by
  have hp : 0 < 1-r := by linarith
  have hs : 0 < 1+r := by linarith
  have hx : 1 + 2*r/(1-r) = (1+r)/(1-r) := by
    field_simp
    ring
  have hy : 2*W/(1-r) < 2*r/(1+r) := by
    rw [div_lt_div_iff₀ hp hs]
    linarith only [(lt_div_iff₀ hs).mp hw]
  rw [hx] at hi
  linarith only [hi,hy]

/-- Exact calibration of the Gaussian example. -/
theorem gaussian_normalization {r σ β : ℝ} (hr : 0 < r) (h1 : r < 1)
    (hb : 0 < β) (hs : σ^2 = r/(β*(1-r^2))) :
    1 + 2*β*σ^2*(1+r) = (1+r)/(1-r) ∧
      2*β*σ^2*(1-r) = 2*r/(1+r) := by
  have hp : 0 < 1-r := by linarith
  have hq : 0 < 1+r := by linarith
  have hu : 0 < 1-r^2 := by nlinarith
  rw [hs]
  constructor <;> field_simp <;> ring

end SeamPressure

#print axioms SeamPressure.kinetic_weight
#print axioms SeamPressure.gram
#print axioms SeamPressure.norm_derivative
#print axioms SeamPressure.odd_plus_cross
#print axioms SeamPressure.martingale_energy
#print axioms SeamPressure.completion
#print axioms SeamPressure.minimizer
#print axioms SeamPressure.odd_bound
#print axioms SeamPressure.differential_bound
#print axioms SeamPressure.sharp_budget
#print axioms SeamPressure.gaussian_normalization
