import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
Finite identities in Cyclic entropy bounds for tunneling in lattice gauge theory.
These statements concern finite real weights, vectors, and matrices.
The existence of measures, transport estimates, and Wilson limits is separate.
-/
namespace CyclicInterface

section Entropy
variable {ι : Type*} (s : Finset ι) (w t : ι → ℝ)

/-- A finite exponential Jensen inequality from the supporting tangent. -/
theorem tangentAverage (hw : ∀ i ∈ s, 0 ≤ w i)
    (one : ∑ i ∈ s, w i = 1) :
    Real.exp (∑ i ∈ s, w i * t i) ≤ ∑ i ∈ s, w i * Real.exp (t i) := by
  let m := ∑ i ∈ s, w i * t i
  have lower : ∀ i ∈ s,
      w i * Real.exp m * (t i - m + 1) ≤ w i * Real.exp (t i) := by
    intro i hi
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t i - m))
      (mul_nonneg (hw i hi) (Real.exp_pos m).le)
    rw [mul_assoc _ _ (Real.exp _), ← Real.exp_add, show m + (t i - m) = t i by ring] at h
    exact h
  have hsum :
      (∑ i ∈ s, w i * Real.exp m * (t i - m + 1)) = Real.exp m := by
    calc
      _ = (∑ i ∈ s, (w i * t i - w i * m + w i) * Real.exp m) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, one]
        change (m - 1*m + 1)*Real.exp m = Real.exp m
        ring
  exact hsum.symm.le.trans (Finset.sum_le_sum lower)

/-- Extract a single interaction from a cyclic density with squared kernel.
The real logarithmic ratio is defined only on positive cut weights. -/
theorem cyclicOverlap (k : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hk : ∀ i ∈ s, 0 < k i)
    (one : ∑ i ∈ s, w i = 1) :
    Real.exp (∑ i ∈ s, w i * (-(Real.log (w i / (k i)^2))/2))
       ≤ ∑ i ∈ s, Real.sqrt (w i) * k i := by
  refine (tangentAverage s w (fun i => -(Real.log (w i / (k i)^2))/2)
    (fun i hi => (hw i hi).le) one).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have wpos := hw i hi
  have kpos := hk i hi
  have lh : Real.log (w i / (k i)^2) = Real.log (w i) - 2 * Real.log (k i) := by
    rw [Real.log_div wpos.ne' (pow_ne_zero 2 kpos.ne'), Real.log_pow]
    norm_num
  rw [lh, show -(Real.log (w i) - 2 * Real.log (k i)) / 2 =
      Real.log (k i) - Real.log (Real.sqrt (w i)) by
      rw [Real.log_sqrt wpos.le]; ring,
    Real.exp_sub, Real.exp_log kpos, Real.exp_log (Real.sqrt_pos.2 wpos)]
  apply le_of_eq
  rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos.2 wpos).ne']
  calc
    _ = Real.sqrt (w i)^2 * k i := by rw [Real.sq_sqrt wpos.le]
    _ = _ := by ring

/-- Exact divergence identity for a finite measure with conditional selection. -/
theorem cutRatio (r y k : ℝ) (hr : 0 < r) (hy : 0 < y) (hk : 0 < k) :
    Real.log (r*y/(k^2)) =
      Real.log r + Real.log y - 2*Real.log k := by
  rw [Real.log_div (mul_pos hr hy).ne' (pow_ne_zero 2 hk.ne'),
       Real.log_mul hr.ne' hy.ne', Real.log_pow]
  norm_num

/-- The fourth-power Hölder loss on an entire column. -/
theorem columnFourth (x : ι → ℝ) :
    (∑ i ∈ s, x i)^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, (x i)^4 := by
  have h1 : (∑ i ∈ s, x i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (x i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) x
  have h2 : (∑ i ∈ s, (x i)^2)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (x i)^4 := by
    have hh : (∑ i ∈ s, (x i)^2)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ((x i)^2)^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => (x i)^2)
    refine hh.trans_eq ?_
    apply congrArg (fun z => (s.card:ℝ) * z)
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = ((∑ i ∈ s, x i)^2)^2 := by ring
    _ ≤ ((s.card:ℝ)*(∑ i ∈ s, (x i)^2))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 _
    _ = (s.card:ℝ)^2*(∑ i ∈ s, (x i)^2)^2 := by ring
    _ ≤ (s.card:ℝ)^2*((s.card:ℝ)*∑ i ∈ s, (x i)^4) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring
end Entropy

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Direction separation at a common point of a decreasing-radius cover. -/
theorem directionSeparation (u v : E) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hv : ‖v‖ = 1) (far : b < ‖a • u - b • v‖) : 1 < ‖u - v‖ := by
  by_contra! h
  have ht := norm_sub_le (a • (u - v)) ((b-a) • v)
  rw [smul_sub, sub_smul, show a • u - a • v - (b • v - a • v) =
      a • u - b • v by abel] at ht
  have h1 : ‖a • (u-v)‖ ≤ a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha h
  have h2 : ‖(b-a) • v‖ = b-a := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith [show ‖a • u - b • v‖ ≤ ‖a • (u-v)‖ + ‖(b-a) • v‖ by
    rw [smul_sub, sub_smul]; exact ht]
end Geometry

/-- Rotation preserves the common mass term at one link. -/
theorem rotationMass (a b x y : ℝ) (unit : a^2 + b^2 = 1) :
    (a*x+b*y)^2 + (a*y-b*x)^2 = x^2+y^2 := by
  calc
    _ = (a^2+b^2)*(x^2+y^2) := by ring
    _ = _ := by rw [unit, one_mul]

/-- Exact difference on a neighboring pair including the antisymmetric term. -/
theorem rotationBond (a b c d x y z w : ℝ) :
    (a*x+b*y)*(c*z+d*w)+(a*y-b*x)*(c*w-d*z)-(x*z+y*w) =
      (a*c+b*d-1)*(x*z+y*w)+(a*d-b*c)*(x*w-y*z) := by ring

/-- The only diagonal loss after centering is quadratic in the change of angle. -/
theorem rotationCost (a b c d : ℝ)
    (ab : a^2+b^2=1) (cd : c^2+d^2=1) :
    1-(a*c+b*d) = ((a-c)^2+(b-d)^2)/2 := by
  linarith only [ab,cd]

/-- The entropy absorption with explicit room for a positive action at the mean. -/
theorem absorption (H T W B : ℝ) (t : 0 ≤ T)
    (control : H + T + W ≤ H/2 + T/4 + W/2 + B) :
    H + T + W ≤ 2*B := by linarith

#print axioms tangentAverage
#print axioms cyclicOverlap
#print axioms cutRatio
#print axioms columnFourth
#print axioms directionSeparation
#print axioms rotationMass
#print axioms rotationBond
#print axioms rotationCost
#print axioms absorption
end CyclicInterface
