import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite identities for "Plaquette laws and low energies in Wilson theory".
The first theorem is the weighted divergence identity for arbitrary
finite families of derivations, allowing a nonzero commutator.
The later lemmas isolate finite cancellations and estimates.
This file does not formalize Wilson integration, regularity or convergence.
-/

namespace FourthWindow

section Derivations

variable {ι A : Type*} [CommRing A]
variable (s : Finset ι) (D : ι → A →+ A) (S : A) (x : ι → A)

/-- Divergence relative to a density with negative log S. -/
def weighted (z : ι → A) : A :=
  ∑ i ∈ s, (z i * D i S - D i (z i))

/-- Derivative of x along itself in the given frame. -/
def transport (i : ι) : A :=
  ∑ j ∈ s, x j * D j (x i)

/-- The sign of the bracket term is fixed by the ordered indices. -/
theorem divergence_identity
    (leibniz : ∀ i a b, D i (a*b) = D i a * b + a * D i b) :
    (∑ j ∈ s, x j * D j (weighted s D S x)) =
      weighted s D S (transport s D x) +
      ∑ i ∈ s, ∑ j ∈ s,
        (x i*x j*D j (D i S) + D j (x i) * D i (x j) -
          x j * (D j (D i (x i)) - D i (D j (x i)))) := by
  simp only [weighted, transport, map_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_sub, leibniz, leibniz]
  ring

end Derivations


/-- Symmetry kills the first-order rotation in either Stein contraction. -/
theorem symmetric_skew {ι : Type*} (s : Finset ι) (F J : ι → ι → ℝ)
    (hf : ∀ i j, F i j = F j i) (hj : ∀ i j, J i j = -J j i) :
    ∑ i ∈ s, ∑ j ∈ s, F i j * J i j = 0 := by
  have h : (∑ i ∈ s, ∑ j ∈ s, F i j * J i j) =
      -(∑ i ∈ s, ∑ j ∈ s, F i j * J i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf j i, hj j i]
    ring
  linarith only [h]

/-- At a dyadic pair of scales with a≥b, the time strip saves the
extra factor a in the position count. -/
theorem strip_scales (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b^4 * a^3 * (a⁻¹)^3 * (b⁻¹)^3 * (a⁻¹)^2 * b = (b/a)^2 := by
  field_simp
  ring

/-- Squaring the largest chord factor in the chain expansion. -/
theorem chain_threshold (r l β k : ℝ) (hβ : 0 < β)
    (h : k^2*r^3*l ≤ β) :
    (r*k)^2*(r*l/β) ≤ 1 := by
  rw [← mul_div_assoc, div_le_iff₀ hβ]
  linarith only [h]

/-- Absorption in the annular moment inequality after division by
the lower moment power and scaling by L to the fourth. -/
theorem annular_absorption (x C : ℝ) (hc : 0 ≤ C)
    (h : x^2 ≤ C*x+C) : x ≤ C+1 := by
  by_contra! hx
  have hp := mul_pos (show 0 < x-C-1 by linarith)
    (show 0 < x+1 by linarith)
  nlinarith only [h,hp]


/-- Reduction of the exponential tilt inequality to a scalar
differential bound with a bounded integrating factor. -/
theorem entropy_step (m r t c : ℝ) (h : r ≤ c + (t*r-m)/2) :
    (2-t)*r+m ≤ 2*c := by
  linarith only [h]

/-- Two inter-center Wick pairings remain after centering. -/
theorem wick_center (a b z d : ℝ) :
    (d^2*a*b + d*(z*z+z*z)) - (d*a)*(d*b) = 2*d*z^2 := by
  ring

/-- Normalization by the traces on two copies of an ideal. -/
theorem ideal_coefficient (d u v z : ℝ) (hd : 0 < d) :
    2*d*z^2*(u/d)*(v/d) = 2*z^2*(u*v/d) := by
  field_simp
  ring

/-- Gaussian coefficient for a radial exponential. -/
theorem radial_integral (d η Z : ℝ) (h : 0 ≤ η) :
    d*Z/(1+η)-d*Z = -d*η*Z/(1+η) := by
  have h1 : 0 < 1+η := by linarith
  field_simp
  ring

/-- Unweighting the limiting gamma density on a finite interval. -/
theorem interval_normalization (a b c : ℝ) :
    c*(b^8/8 - a^8/8) / 5040 = c*(b^8-a^8)/40320 := by
  ring

/-- At the rescaled pressure endpoint the fourth power is exact. -/
theorem pressure_scaling (t a β l s : ℝ)
    (ha : 0 < a) (hb : 0 < β)
    (h : s*l = t*a*β) :
    s^4 * (l^2)^2 / (a^4 * β^4) = t^4 := by
  rw [show s^4 * (l^2)^2 = (s*l)^4 by ring, h]
  field_simp
  ring


/-- Finite conditional independence converts a connected law
to the mean product of conditional deviations. -/
theorem conditional_covariance {ι : Type*}
    (s : Finset ι) (w a b : ι → ℝ) (p q : ℝ)
    (hw : ∑ i ∈ s, w i = 1)
    (ha : ∑ i ∈ s, w i * a i = p)
    (hb : ∑ i ∈ s, w i * b i = q) :
    (∑ i ∈ s, w i * a i * b i) - p*q =
      ∑ i ∈ s, w i * (a i - p) * (b i - q) := by
  calc
    _ = (∑ i ∈ s, w i * a i * b i) -
          (∑ i ∈ s, w i * a i) * q -
          (∑ i ∈ s, w i * b i) * p +
          (∑ i ∈ s, w i) * (p*q) := by
          rw [ha, hb, hw]
          ring
    _ = _ := by
          simp only [Finset.sum_mul, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

/-- Variation estimate for the product error after expansion. -/
theorem product_error (a b u v : ℝ) :
    |(a+u)*(b+v) - a*b| ≤ |a| * |v| + |u| * |b| + |u| * |v| := by
  rw [show (a+u)*(b+v) - a*b = (a*v + u*b)+u*v by ring]
  rw [← abs_mul, ← abs_mul, ← abs_mul]
  exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)

#print axioms divergence_identity

#print axioms symmetric_skew
#print axioms strip_scales
#print axioms chain_threshold
#print axioms annular_absorption
#print axioms entropy_step
#print axioms wick_center
#print axioms ideal_coefficient
#print axioms radial_integral
#print axioms interval_normalization
#print axioms pressure_scaling
#print axioms conditional_covariance
#print axioms product_error

end FourthWindow
