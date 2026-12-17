import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Scalar steps of "A compact spin model with a transfer gap and a massless
periodic limit". These lemmas do not formalize Gaussian integration,
spectral theory, measure convergence or the infinite-volume construction.
-/
namespace CompactTransfer

/-- If the full active integral has logarithm z and the compression
fraction is t, Jensen yields the first inequality in either case. -/
theorem compression_endpoint (t z a : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 1) (ha : a ≤ t*z) :
    a ≤ max 0 z := by
  rcases le_total 0 z with hz|hz
  · exact le_trans (le_trans ha (by simpa using mul_le_mul_of_nonneg_right hu hz))
      (le_max_right _ _)
  · exact le_trans (le_trans ha (mul_nonpos_of_nonneg_of_nonpos ht hz)) (le_max_left _ _)

/-- Bounding the extra half of a spatial bond by the unperturbed
supremum costs a quarter power, bounded by a full power. -/
theorem spatial_half (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
    u^12 / (u^4*u) = u^7 ∧ u^7 ≤ 1 := by
  constructor
  · field_simp
    ring
  · simpa using pow_le_pow_left₀ hu.le hu' 7

theorem pressure_cost (u : ℝ) (hu : 0 < u) :
    u^24 / u^4 = u^20 := by
  field_simp
  ring

theorem slice_cost (N : ℝ) (hn : 0 < N) :
    N^3 * (1/N)^7 = 1/N^4 := by
  field_simp
  ring

theorem cube_cost (N : ℝ) (hn : 0 < N) :
    N^4 * (1/N)^20 = 1/N^16 := by
  field_simp
  ring

/-- The gap denominator stays much larger than the perturbation. -/
theorem overlap (r u v e : ℝ) (hr : r < 1)
    (hl : 1-2*e ≤ v) (hu : v ≤ u+r*(1-u)) :
    1-u ≤ 2*e/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
  linarith only [hl,hu]

theorem rayleigh_normalization (r a b e : ℝ) (hr : 0 ≤ r)
    (hb : 0 < b) (ha : a ≤ r+e) (hl : 1-e ≤ b) :
    a/b-r ≤ (1+r)*e/b := by
  rw [sub_le_iff_le_add]
  apply (div_le_iff₀ hb).mpr
  have h := mul_le_mul_of_nonneg_left hl hr
  have hdiv := div_mul_cancel₀ ((1+r)*e) hb.ne'
  linarith only [ha,h,hdiv]

/-- First and second Gibbs moments control the squared deviation. -/
theorem variance_control (m₁ m₂ a e : ℝ) (ha : 0 ≤ a)
    (h₁ : a-e ≤ m₁) (h₂ : m₂ ≤ a^2+e) :
    m₂-2*a*m₁+a^2 ≤ (1+2*a)*e := by
  linarith only [mul_le_mul_of_nonneg_left h₁ ha,h₂]

/-- The infinite-line oscillator Green function solves the unit source
equation at the origin for q = exp(−ω). -/
theorem oscillator_source (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    (q+1/q)*(q/(1-q^2))-2*q*(q/(1-q^2))=1 := by
  have hn : 1-q^2 ≠ 0 := by
    have hp := mul_pos (sub_pos.mpr hu) (show 0 < 1+q by positivity)
    linarith only [hp]
  field_simp
  ring

theorem oscillator_off_source (q x : ℝ) (hq : 0 < q) :
    (q+1/q)*q*x-x-q^2*x = 0 := by
  field_simp
  ring

#print axioms compression_endpoint
#print axioms spatial_half
#print axioms pressure_cost
#print axioms slice_cost
#print axioms cube_cost
#print axioms overlap
#print axioms rayleigh_normalization
#print axioms variance_control
#print axioms oscillator_source
#print axioms oscillator_off_source
end CompactTransfer
