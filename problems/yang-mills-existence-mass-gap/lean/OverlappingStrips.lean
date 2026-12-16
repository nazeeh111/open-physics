import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar estimates in "Overlapping thermal strips and sparse repairs on Wilson tori".
The transfer representations, independence of conditional draws, and geometric
filling and repair are mathematical hypotheses outside these algebraic checks.
-/

namespace OverlappingStrips

/-- The lower bound on a log kernel from the affinity estimate and
the upper bound at the complementary separation. -/
theorem complementary (s t h w b : ℝ)
    (ha : w ≤ s+t-w-2*h) (ht : t ≤ h+b) :
    2*w+h-b ≤ s := by
  linarith only [ha,ht]

/-- The entropy cost after including the common endpoints exactly once. -/
theorem entropy (k q d s h w t b c : ℝ) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hs : s ≤ h+b) (ht : 2*w+h-c ≤ t) :
    k-d+2*q*(s-t) ≤ k+2*q*(b+c-2*w) := by
  have hst : s-t ≤ b+c-2*w := by linarith only [hs,ht]
  linarith only [mul_le_mul_of_nonneg_left hst hq, hd]

/-- A partial row leaves an unmarked remainder. The normalization converts
its logarithmic contribution to the pressure difference. -/
theorem remainder (s t a fs ft : ℝ) (hs : 0 < s) (h : s ≤ t)
    (ha : t*a ≤ t*ft) :
    (t-s)*a + s*fs - t*ft ≤ s*(fs-ft) := by
  have hp := le_of_mul_le_mul_left ha (hs.trans_le h)
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h)]

/-- Absorption using one occupied layer, even in a very long column. -/
theorem occupied (u j H : ℝ) (hj : 1 ≤ j) (hu : u ≤ H/4-1) (hh : 4 ≤ H) :
    u + j*(-H/2+1) ≤ -j*H/4 := by
  have hp : 0 ≤ H/4-1 := by linarith only [hh]
  linarith only [hu, mul_le_mul_of_nonneg_right hj hp]

/-- Balancing the expected cost of sweeping and subdividing the coarse grid. -/
theorem sweep (r k V : ℝ) (hr : 0 < r) (hv : V ≤ 8*r^3*k) :
    r*k + V/r^2 ≤ 9*r*k := by
  have he : V/r^2 ≤ 8*r*k := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hv]
  linarith only [he]

#print axioms complementary
#print axioms entropy
#print axioms remainder
#print axioms occupied
#print axioms sweep
end OverlappingStrips
