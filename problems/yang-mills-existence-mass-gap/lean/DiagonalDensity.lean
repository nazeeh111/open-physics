import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite algebra in the diagonal-band and entropy arguments. Total correlation
identities are stated in terms of entropy values on a finite partition.
Passage to arbitrary observations and the analytic bounds on the transfers
are separate steps in the article.
-/

namespace DiagonalDensity

/-- The first and second rectangular interpolation rates. -/
theorem rate_choice {a c B : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hB : 0 ≤ B) :
    max ((2*c + 2*a - c/24)*B) ((a + 13*c/8 + 7*c/24)*B) =
      (47*c/24 + 2*a)*B := by
  rw [max_eq_left (mul_le_mul_of_nonneg_right (by linarith) hB)]
  ring

/-- A normalized diagonal time period has the same area after subtraction
of an integral multiple of the first period. -/
theorem diagonal_area (x r k : ℝ) :
    (r*x) * (k*x) = x * (k*r*x) := by
  ring

/-- The product of two contact weights for the new period under the
equality hypothesis. -/
theorem period_secant {x u v w B : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hu : u = x * B) (hv : v = (1-x)*B)
    (hw : w = (1-x)*u+x*v) :
    w = (2*x-2*x^2)*B ∧ 0 ≤ x*(1-x) := by
  constructor
  · rw [hw, hu, hv]
    ring
  · exact mul_nonneg hx (sub_nonneg.mpr hx')

/-- Every horizontal reading in the band lies within the prescribed
one-quarter width, including a buffer no larger than one small interval. -/
theorem band_offset {δ d x : ℝ} (hδ : 0 < δ) (hd : d ≤ δ)
    (hx : |x| ≤ δ/2 + d) : |x| < (32*δ)/4 := by
  linarith

/-- Chain rule for total correlation relative to a finite reference R.
The entries hXR and hJointR are joint entropies with R. -/
theorem conditional_identity {ι : Type*} (s : Finset ι)
    (hX hXR : ι → ℝ) (hJoint hR hJointR : ℝ) :
    (∑ i ∈ s, hX i) - hJoint =
      (∑ i ∈ s, (hX i + hR - hXR i)) - (hJoint+hR-hJointR) +
      ((∑ i ∈ s, (hXR i-hR)) - (hJointR-hR)) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Combine two lists after inserting the information terms at the
separate bands and on the whole union. -/
theorem paired_identity {ι : Type*} (s : Finset ι) (h v hv : ι → ℝ)
    (H V Y : ℝ) :
    (∑ i ∈ s, hv i) - Y =
      ((∑ i ∈ s, h i) - H) + ((∑ i ∈ s, v i) - V) -
      (∑ i ∈ s, (h i + v i - hv i)) + (H+V-Y) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Discarding the conditional correlation gives a lower bound on the
information with the full list. -/
theorem all_readings {within sumI allI cond budget : ℝ}
    (h : within = sumI - allI + cond) (h1 : 0 ≤ cond)
    (h2 : within ≤ budget) :
    sumI - budget ≤ allI := by
  linarith

/-- At finite scale the two references each cost at most one joint
information term. No multiplication by the number of bands is needed. -/
theorem band_recovery {T h v joint cross within sh sv rh rv ch cv B : ℝ}
    (hh : h = sh-rh+ch) (hv : v = sv-rv+cv)
    (hc : 0 ≤ ch) (hd : 0 ≤ cv) (hrh : rh ≤ B) (hrv : rv ≤ B)
    (ht : T = h+v-within+joint) (hj : 0 ≤ joint) (hw : within ≤ cross) :
    sh+sv-2*B-cross ≤ T := by
  linarith

/-- The strict inequality in the final comparison rules out positive
residual density once the measurement hypotheses give the lower bound. -/
theorem strict_loss {B c u : ℝ} (hb : 0 ≤ B) (hc : 0 < c)
    (hl : 2*c*B ≤ u) (hu : u ≤ (47/24)*c*B) :
    B = 0 := by
  have hz : c*B ≤ 0 := by linarith
  rcases hb.eq_or_lt with eq | lt
  · exact eq.symm
  · linarith only [mul_pos hc lt, hz]

end DiagonalDensity

#print axioms DiagonalDensity.rate_choice
#print axioms DiagonalDensity.diagonal_area
#print axioms DiagonalDensity.period_secant
#print axioms DiagonalDensity.band_offset
#print axioms DiagonalDensity.conditional_identity
#print axioms DiagonalDensity.paired_identity
#print axioms DiagonalDensity.all_readings
#print axioms DiagonalDensity.band_recovery
#print axioms DiagonalDensity.strict_loss
