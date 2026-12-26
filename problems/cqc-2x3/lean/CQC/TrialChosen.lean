import CQC.TrialQuadratic
import CQC.ScoreLaws

/-! The trial in the label channel is chosen to cancel the residual
terms from both the phase and the scalar supporting plane. Here J and
L denote the perturbations after division by the positive weight. -/
noncomputable section
namespace CQC.Testing.Trial
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder

def chosen (U V Y Z J L : Mat B) (c h x z : ℝ) :=
  h • V - Y - Z + (h*c*x) • offset U J L z + (h*c/2) • oddCost U J L

theorem scale_herm {K : Mat B} (hk : K.IsHermitian) (a : ℝ) : (a • K).IsHermitian := by
  rw [IsHermitian,conjTranspose_smul,star_trivial,hk.eq]

theorem symmetric_pair {U V : Mat B} (hu : U.IsHermitian) (hv : V.IsHermitian) :
    (U*V+V*U).IsHermitian := by
  rw [IsHermitian,conjTranspose_add,conjTranspose_mul,conjTranspose_mul,hu.eq,hv.eq,add_comm]

theorem chosen_star {U V Y Z J L : Mat B}
    (hu : U.IsHermitian) (hv : V.IsHermitian) (hy : Y.IsHermitian) (hz : Z.IsHermitian)
    (hj : J.IsHermitian) (hl : L.IsHermitian) (c h x z : ℝ) :
    (chosen U V Y Z J L c h x z).IsHermitian := by
  have a : (offset U J L z).IsHermitian :=
    ((scale_herm hu _).add (scale_herm hj _)).add (scale_herm hl _)
  have b : (oddCost U J L).IsHermitian :=
    (scale_herm (symmetric_pair hu hj) _).add (scale_herm (symmetric_pair hj hl) _)
  exact ((((scale_herm hv _).sub hy).sub hz).add (scale_herm a _)).add (scale_herm b _)

theorem chosen_exp (N U V Y Z J L : Mat B) (c h x z : ℝ) :
    expect N (chosen U V Y Z J L c h x z) =
      h * expect N V - expect N Y - expect N Z +
        h*c*x * expect N (offset U J L z) + h*c/2 * expect N (oddCost U J L) := by
  simp only [chosen,exp_add,exp_sub,exp_scale]

theorem balance (g a b k n p u v w r t f c h x z : ℝ)
    (h1 : 2*(h*b-k-n+h*c*x*p+h*c/2*(v-z*w))-g-h*b ≤ h*a)
    (h2 : -u-v-2*x*p ≤ r) (h3 : t+2*n ≤ h*f)
    (hh : 0 < h) (hc : 0 ≤ c) :
    h*b-2*k+t-h*c*(u+z*w)-g ≤ h*(a+c*r+f) := by
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (mul_nonneg hh.le hc),h3]

end CQC.Testing.Trial
