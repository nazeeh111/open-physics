import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Pointwise algebra in the shell transmission estimates. Integrability,
conditional expectations, reflection positivity and all spectral or
limiting arguments are hypotheses or remain in the analytic proof.
-/

namespace ShellTransmission

/-- Orthogonal projection splits squared norm into retained and lost parts. -/
theorem retained_fraction (x y z : ℝ) (hx : 0 < x)
    (h : x^2 = y^2 + z^2) :
    1 - z^2 / x^2 = (y / x)^2 := by
  rw [div_pow, sub_eq_iff_eq_add, ← add_div, ← h]
  exact (div_self (pow_ne_zero 2 hx.ne')).symm

/-- The stationary momentum lies between the massless value and
the maximizer of the Gaussian weight. The input v is the speed u/E. -/
theorem optimal_momentum (η u p σ v : ℝ)
    (hη : 0 < η) (hσ : σ ≤ 1) (h0 : 0 ≤ v) (h1 : v ≤ 1)
    (h : 2*η*(u-p) = 1-(1-σ)*v) :
    p + σ/(2*η) ≤ u ∧ u ≤ p + 1/(2*η) := by
  have hη' : 0 < 2*η := by linarith
  constructor
  · rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hη']
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hσ) (sub_nonneg.mpr h1)]
  · rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hη']
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hσ) h0]

/-- The mass shell gives strict excess even when the optimizer
reaches the lower momentum endpoint. -/
theorem massive_excess (E u m b : ℝ) (he : 0 ≤ E) (hm : 0 < m)
    (h : E^2 = m^2 + u^2) (hu : b ≤ u) : b < E := by
  have h' : u < E := by nlinarith only [he, h, sq_pos_of_pos hm]
  exact lt_of_le_of_lt hu h'


/-- Both signs in the median truncation can be summed before Cauchy. -/
theorem two_sign_split (a b : ℝ) :
    (max a 0 - max b 0)^2 + (max (-a) 0 - max (-b) 0)^2 ≤ (a-b)^2 := by
  rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb
  · rw [max_eq_right ha, max_eq_right hb,
        max_eq_left (neg_nonneg.mpr ha), max_eq_left (neg_nonneg.mpr hb)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb,
        max_eq_left (neg_nonneg.mpr ha), max_eq_right (neg_nonpos.mpr hb)]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg ha hb]
  · rw [max_eq_left ha, max_eq_right hb,
        max_eq_right (neg_nonpos.mpr ha), max_eq_left (neg_nonneg.mpr hb)]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha hb]
  · rw [max_eq_left ha, max_eq_left hb,
        max_eq_right (neg_nonpos.mpr ha), max_eq_right (neg_nonpos.mpr hb)]
    linarith

/-- After coarea, x is the normalized squared disagreement cost
and q the fraction of the second moment lost by the two signs. -/
theorem two_sign_cost (x q c : ℝ) (hc : 0 ≤ c)
    (hq : q ≤ 1-c) (h : x ≤ q*(2-q)) :
    x ≤ 1-c^2 := by
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hq)
      (show 0 ≤ 1-q+c by linarith only [hc, hq])]

/-- Same-weight reflection estimate. The input h represents
Cauchy–Schwarz with paired expectation at least B minus error ε. -/
theorem reflected_pair (A B ε : ℝ) (hb : 0 < B)
    (he : 0 ≤ ε) (hs : 4*ε ≤ B)
    (h : (B-ε)^2 ≤ A^2*(B+ε)) :
    B/4 ≤ A^2 := by
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hb he)
  nlinarith only [h, mul_nonneg hb.le (sub_nonneg.mpr hs), sq_nonneg ε]

#print axioms retained_fraction
#print axioms optimal_momentum
#print axioms massive_excess
#print axioms two_sign_split
#print axioms two_sign_cost
#print axioms reflected_pair

end ShellTransmission
