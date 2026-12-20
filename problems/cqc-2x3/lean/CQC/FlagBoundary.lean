import CQC.TwinPencil
import Mathlib.Tactic.FieldSimp

/-! Algebra used at the boundary of the admissible weight region.
This file does not contain the passage to a limit in Haar measure. -/

noncomputable section
namespace CQC.Flag.Boundary

def energy (v a : ℝ) : ℝ := v*(a-(1-v))+(1-v)*(1-a)
def numerator (v a : ℝ) : ℝ := v*(2*(a-(1-v))-v)

theorem energy_pos {v a : ℝ} (hv : 0 < v) (hv1 : v < 1)
    (ha : 1-v < a) (ha1 : a < 1) :
    0 < energy v a := by
  unfold energy
  exact add_pos (mul_pos hv (sub_pos.mpr ha))
    (mul_pos (sub_pos.mpr hv1) (sub_pos.mpr ha1))

theorem cutoff_identity {a H : ℝ} (v : ℝ) (h : a*H = 1) (z : ℝ) :
    (numerator v a-z*energy v a)*H =
    2*v-z*(2*v-1)-(1-(1-z)*(1-v)^2)*H := by
  unfold numerator energy
  linear_combination (2*v-z*(2*v-1))*h

theorem deficit (v a u w r : ℝ) :
    v*((2-u-w)*(a-(1-v))-v)
      - ((1-v)*u*(1-(1-w)*a)+(1-v)*w*(1-(1-u)*a)+2*(1-v)*r) =
    numerator v a-(u+w)*energy v a-2*(1-v)*(a*u*w+r) := by
  unfold numerator energy
  ring

theorem endpoint {v a u w r : ℝ} (h : 0 < energy v a) :
    numerator v a / energy v a ≤ u+w + 2*(1-v)*(a*u*w+r) / energy v a ↔
      numerator v a ≤ (u+w)*energy v a+2*(1-v)*(a*u*w+r) := by
  rw [div_le_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']

theorem compact_threshold {E m u w g a r : ℝ} (hE : 0 < E)
    (h : u+w+2*g*(a*u*w+r)/E < m)
    (hg : 0 ≤ g) (hprod : 0 ≤ a*u*w) (hr : 0 ≤ r) : u+w < m := by
  have t := div_nonneg (mul_nonneg (show 0 ≤ 2*g by positivity) (add_nonneg hprod hr)) hE.le
  linarith

theorem nondegenerate {u w L d m k h t : ℝ}
    (hL : 0 < L) (hf : u+w+d*t < m) (hu : 0 ≤ u)
    (hw : m+k/L-h^2/L^2 ≤ w) : d*L*t ≤ -k+h^2/L := by
  have e : k/L-h^2/L^2+d*t ≤ 0 := by linarith
  have x := mul_nonpos_of_nonneg_of_nonpos hL.le e
  have id : L*(k/L-h^2/L^2+d*t)=k-h^2/L+d*L*t := by
    field_simp
    ring
  rw [id] at x
  linarith

theorem jacobian {p c q L h z : ℝ} (hz : 0 < z) :
    (2*h*p*z/(q*L))*(c/(q*z))=2*h*p*c/(q^2*L) := by
  by_cases hq : q = 0
  · simp [hq]
  by_cases hl : L = 0
  · simp [hl]
  field_simp
  ring

theorem area_factor {integral single : ℝ} (h : single = 3*integral) :
    9*(single+single)=54*integral := by rw [h]; ring

end CQC.Flag.Boundary
