import CQC.SignalSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A way to compare entropies without differentiating at zero.
Shift each eigenvalue by t. A finite difference of two equally
normalized spectra vanishes at infinity. Its derivative for t > 0
is a log determinant ratio. Zero eigenvalues are allowed throughout. -/
noncomputable section
namespace CQC.TwoSignals.Shift
open Finset Filter Topology CQC.Entropy
set_option maxHeartbeats 4400000

def err (x t : ℝ) : ℝ :=
  (t+x)*Real.log (t+x) - (t*Real.log t + x*(Real.log t+1))

theorem err_range {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    0 ≤ err x t ∧ err x t ≤ x^2/t := by
  have ha : 0 < t+x := by positivity
  have hu : 0 < (t+x)/t := by positivity
  have e : err x t = (t+x)*Real.log ((t+x)/t) - x := by
    rw [Real.log_div ha.ne' ht.ne',err]
    ring
  rw [e]
  constructor
  · have low := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hu) ha.le
    rw [inv_div,mul_sub,mul_one,mul_div_cancel₀ _ ha.ne'] at low
    linarith only [low]
  have up := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) ha.le
  refine le_trans (sub_le_sub up (le_refl x)) ?_
  field_simp
  exact le_of_eq (by ring)

theorem err_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (err x) atTop (𝓝 0) := by
  have k : Tendsto (fun t : ℝ => x^2/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
    ((eventually_gt_atTop 0).mono fun _ ht => (err_range hx ht).1)
    ((eventually_gt_atTop 0).mono fun _ ht => (err_range hx ht).2)

variable {ι : Type*} [Fintype ι]

def phi (x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, (t+x i)*Real.log (t+x i)
noncomputable def poly (x : ι → ℝ) (t : ℝ) : ℝ := ∏ i, (t+x i)
def loss (x y : ι → ℝ) (t : ℝ) := phi x t - phi y t

theorem poly_pos {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t) :
    0 < poly x t :=
  prod_pos fun i _ => add_pos_of_pos_of_nonneg ht (hx i)

theorem phi_cont (x : ι → ℝ) : Continuous (phi x) := by
  refine continuous_finset_sum _ fun i _ => ?_
  exact Real.continuous_mul_log.comp (continuous_id.add continuous_const)

theorem deriv_phi {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phi x) (Real.log (poly x t) + ∑ _i : ι, (1:ℝ)) t := by
  rw [poly,Real.log_prod _ _ (fun i _ => (add_pos_of_pos_of_nonneg ht (hx i)).ne'),
    ← sum_add_distrib]
  unfold phi
  refine HasDerivAt.sum fun i _ => ?_
  have h := Real.hasDerivAt_mul_log (add_pos_of_pos_of_nonneg ht (hx i)).ne'
  simpa only [mul_one,Function.comp_def] using h.comp t ((hasDerivAt_id' t).add_const (x i))

theorem loss_cont (x y : ι → ℝ) : Continuous (loss x y) := (phi_cont x).sub (phi_cont y)

theorem deriv_loss {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (loss x y) (Real.log (poly x t) - Real.log (poly y t)) t := by
  exact ((deriv_phi hx ht).sub (deriv_phi hy ht)).congr_deriv (by ring)

theorem loss_zero (x y : ι → ℝ) : loss x y 0 = CQC.Entropy.entropy y - CQC.Entropy.entropy x := by
  simp only [loss,phi,zero_add,CQC.Entropy.entropy]
  ring

theorem loss_limit {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (equal : ∑ i, x i = ∑ i, y i) :
    Tendsto (loss x y) atTop (𝓝 0) := by
  have lim (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
      Tendsto (fun t : ℝ => ∑ i, err (z i) t) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (univ : Finset ι) (fun i _ => err_limit (hz i))
  have e : loss x y = fun t => (∑ i, err (x i) t) - ∑ i, err (y i) t := by
    funext t
    simp only [loss,phi,err,sum_sub_distrib,sum_add_distrib,← sum_mul,equal]
    ring
  rw [e]
  simpa only [sub_zero] using (lim x hx).sub (lim y hy)

end CQC.TwoSignals.Shift
#print axioms CQC.TwoSignals.Shift.err_range
#print axioms CQC.TwoSignals.Shift.err_limit
#print axioms CQC.TwoSignals.Shift.poly_pos
#print axioms CQC.TwoSignals.Shift.phi_cont
#print axioms CQC.TwoSignals.Shift.deriv_phi
#print axioms CQC.TwoSignals.Shift.loss_cont
#print axioms CQC.TwoSignals.Shift.deriv_loss
#print axioms CQC.TwoSignals.Shift.loss_zero
#print axioms CQC.TwoSignals.Shift.loss_limit
