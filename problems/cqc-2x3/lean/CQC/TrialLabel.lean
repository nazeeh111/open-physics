import CQC.TrialForm
import CQC.ScoreLaws
import CQC.TestInformation

/-! The variational estimate for the second (label) cost in centered
variables. The trial matrix is arbitrary and self-adjoint. -/
noncomputable section
namespace CQC.Testing.Trial
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder

theorem gamma_scale (C T H : Mat B) (h : ℝ) :
    gamma C T (h • H) = h^2 * gamma C T H := by
  simp only [gamma,skew,Matrix.mul_smul,Matrix.smul_mul,exp_scale,trace_smul,Complex.smul_re,
    smul_eq_mul]
  ring

theorem gamma_shift {H T C : Mat B} (hh : H.IsHermitian) (ht : T.IsHermitian)
    (hc : T*T = C) (h1 : (trace C).re = 1) (z : ℝ) :
    gamma C T (H-z • 1) = gamma C T H - 2*z*expect C H + z^2 := by
  have a := shift_skew hh ht z
  rw [hc] at a
  rw [gamma,a,gamma]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,exp_sub,exp_scale,exp_one,h1]
  ring

end CQC.Testing.Trial

namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem centered_label (R : Setting) {M : Mat AB} (hi : Interior M)
    {K : Mat B} (hk : K.IsHermitian) :
    2*expect (residual R M) K - gamma (redB M) (qroot (redB M)) K -
      variance (bornTable R M) ≤ labelCost R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have hc : (trace (redB M)).re = 1 := by rw [redB_trace,hs.2,Complex.one_re]
  have hr := redB_psd hs.1
  have ha : (K - (-mean (bornTable R M)) • 1).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,hk.eq]
  have hl := label_variational R hi.1 ha
  rw [exp_sub,exp_scale,exp_one,imbalance_mean R hs,
    gamma_shift hk (qroot_star hr) (qroot_square hr) hc] at hl
  rw [residual,sub_exp,scale_exp,labelCost,measuredCost]
  linarith only [hl]

theorem label_trial (R : Setting) {M : Mat AB} (hi : Interior M)
    {K : Mat B} (hk : K.IsHermitian) {h : ℝ} (hh : 0 < h) :
    2*expect (residual R M) K - gamma (redB M) (qroot (redB M)) K/h -
      h*variance (bornTable R M) ≤ h*labelCost R M := by
  have ha : (h⁻¹ • K).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,hk.eq]
  have hl := mul_le_mul_of_nonneg_left (centered_label R hi ha) hh.le
  rw [exp_scale,gamma_scale] at hl
  refine le_trans (le_of_eq ?_) hl
  field_simp
  ring

end CQC.Cover.Physical.Bloch
