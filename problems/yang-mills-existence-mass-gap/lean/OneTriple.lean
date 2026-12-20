import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Scalar and spectral-cut calculations from One stress three-point function
and the full vacuum threshold. The support, locality, analytic continuation
and Wilson bounds remain separate mathematical inputs.
-/
namespace OneTriple

/-- On the endpoint arc the unchanged minus coordinate costs at most u/a. -/
theorem carry {B b a d u r : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hB : b ≤ B) (h : a*d = b^2) (hr : r*a ≤ u) :
    u+(B^2-b^2)*r/d ≤ (B/b)^2*u := by
  have h1 : r/d ≤ u/b^2 := by
    rw [div_le_div_iff₀ hd (by positivity), ← h]
    nlinarith only [mul_le_mul_of_nonneg_right hr hd.le]
  have h2 : 0 ≤ B^2-b^2 := by nlinarith
  calc
    _ = u+(B^2-b^2)*(r/d) := by ring
    _ ≤ u+(B^2-b^2)*(u/b^2) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 h2)
    _ = _ := by field_simp; ring

/-- First-term exclusion at the second physical scale. -/
theorem second_cut {s μ e : ℝ} (hs : 0 < s) (hm : 0 < μ) (hu : μ < 1/4)
    (h0 : 0 ≤ e) (he : e ≤ μ*s/64) :
    4*e*(e+12*s) < μ*s^2 := by
  have h : e+12*s ≤ 13*s := by
    nlinarith [mul_le_mul_of_nonneg_right hu.le hs.le]
  calc
    _ ≤ 4*(μ*s/64)*(13*s) := by
      have k : 4*e ≤ 4*(μ*s/64) := by linarith
      exact mul_le_mul k h (by positivity) (by positivity)
    _ < _ := by nlinarith only [show 0 < μ*s^2 by positivity]

/-- At the lower radii the cosine is strictly inside the allowed angle range. -/
theorem angles {k D : ℝ} (hk : 0 < k) (hd : D^2 ≤ k^2/4) :
    -(1:ℝ)/8 ≤ -(D^2)/(2*k^2) ∧ -(D^2)/(2*k^2) ≤ 0 := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg D)) (by positivity)

/-- Composition of the two gap bounds for perpendicular windows. -/
theorem excess {M V k μ m : ℝ}
    (hM : M = Real.sqrt μ*V/(64*k)) (h : μ*M/640 ≤ m) :
    μ*Real.sqrt μ/40960*(V/k) ≤ m := by
  rw [hM] at h
  convert h using 1
  ring

/-- Both nonzero windows get a strict excess under a common gap. -/
theorem strict_edge {x y m a b Λ : ℝ} (hm : 0 < m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a^2 = x^2 + m^2)
    (hy : b^2 = y^2 + m^2) (hΛ : a+b ≤ Λ) : x+y < Λ := by
  have h1 : x < a := by nlinarith [sq_pos_of_pos hm]
  have h2 : y < b := by nlinarith [sq_pos_of_pos hm]
  linarith

/-- Normalizing a triple by three copies of the pair removes a real
calibration of either sign. -/
theorem calibration (z t : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c^3*z)^2/(c^2*t)^3 = z^2/t^3 := by
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 hc)

/-- A coefficient-weighted sum inherits a common Wick phase. -/
theorem common_phase (I c z d w : ℂ) :
    c*(I*z)+d*(I*w) = I*(c*z+d*w) := by ring

/-- The dyadic progressions give arbitrarily late readings of the same offset. -/
theorem schedule (j n : ℕ) :
    2^j+2^(j+1)*n = 2^j*(2*n+1) ∧ n < 2^j*(2*n+1) := by
  constructor
  · ring
  · have h : 1 ≤ (2:ℕ)^j := Nat.succ_le_of_lt (by positivity)
    nlinarith

/-- Sharpness of the unfiltered rate bounds as an implication.
This uses the physical comparisons as hypotheses. -/
theorem unfiltered {μ m M Λ : ℝ} (hu : 0 < μ)
    (h : μ*M/640 ≤ m) (hd : m ≤ M) (he : Λ = 2*M) :
    (0 < Λ ↔ 0 < m) ∧ μ/1280 * Λ ≤ m ∧ m ≤ Λ/2 := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro hL
    have hM : 0 < M := by linarith
    linarith [mul_pos hu hM]
  · intro hpos
    linarith
  · rw [he]
    linarith
  · linarith

#print axioms carry
#print axioms second_cut
#print axioms angles
#print axioms excess
#print axioms strict_edge
#print axioms calibration
#print axioms common_phase
#print axioms schedule
#print axioms unfiltered
end OneTriple
