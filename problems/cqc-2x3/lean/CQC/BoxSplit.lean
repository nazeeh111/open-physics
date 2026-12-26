import CQC.SmallGamma
import CQC.TrialChosen

/-! Splitting the Simpson form at an arbitrary positive interior
weight. The proof retains the mixed term until the final square. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

theorem split_arithmetic {a b c h t : ℝ} (ht : 0 < t) (hh : t < h)
    (hn : 0 ≤ (h-t)^2*a - 2*((h-t)*t*c) + t^2*b) :
    (a+2*c+b)/h ≤ a/t + b/(h-t) := by
  have hp := sub_pos.mpr hh
  have h0 := ht.trans hh
  have he : a/t+b/(h-t)-(a+2*c+b)/h =
      ((h-t)^2*a - 2*((h-t)*t*c) + t^2*b)/(t*(h-t)*h) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg hn (by positivity)

theorem split_price {C K L : Mat B} (hc : C.PosSemidef)
    (hk : K.IsHermitian) (hl : L.IsHermitian) {h t : ℝ} (ht : 0 < t) (hh : t < h) :
    pricing C (K+L)/h ≤ pricing C K/t + pricing C L/(h-t) := by
  have h0 := price_nonneg hc ((scale_herm hk (h-t)).sub (scale_herm hl t))
  rw [price_diff,price_scale,price_scale,bil_scale,bil_comm,bil_scale,bil_comm C L K] at h0
  rw [price_sum]
  exact split_arithmetic ht hh (by linarith only [h0])

theorem square_scale (C H : Mat B) (x : ℝ) : square C (x • H) = x^2 * square C H := by
  simp only [square,Matrix.smul_mul,Matrix.mul_smul,exp_scale]
  ring

theorem skew_scale (C T H : Mat B) (x : ℝ) : skew C T (x • H) = x^2 * skew C T H := by
  simp only [skew,Matrix.smul_mul,Matrix.mul_smul,exp_scale,trace_smul,
    Complex.smul_re,smul_eq_mul]
  ring

theorem divided {x : ℝ} (hx : 0 < x) (H : Mat B) : x • (x⁻¹ • H) = H := by
  rw [smul_smul,mul_inv_cancel₀ hx.ne',one_smul]

end CQC.Cover.Boxes
