import CQC.EdgeAverage
import CQC.EdgeQuadratic

/-! A quotient formula for the reciprocal and the corrected entropy. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

def J (s t : ℝ) := av 0 s t 0 0
def base (s t : ℝ) := J s t - J 0 t - c*s*h t
def coef (s t : ℝ) := base s t / s
def reciprocal (s t : ℝ) := s / base s t

theorem av_zero (s t a b : ℝ) : av 0 s t a b = J s t := by
  simp only [J,av,term,pow_zero,mul_one]

theorem J_eq (s t : ℝ) :
    J s t = ∫ θ, moment 0 0 (arg s t θ) ∂law := by
  simp only [J,av,term,pow_zero,mul_one]

theorem first_moment {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    moment 0 1 s = fp s := by
  have e : HasDerivAt (moment 0 0) (fp s) s := by
    apply (deriv_f hs ht).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs ht] with u hu
    exact moment_f hu.1.le hu.2
  simpa using (moment_deriv 0 0 ht).unique e

theorem second_moment {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    moment 0 2 s = fpp s/2 := by
  have e : HasDerivAt (moment 0 1) (fpp s) s := by
    apply (deriv_fp hs ht).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs ht] with u hu
    exact first_moment hu.1 hu.2
  have he := (moment_deriv 0 1 ht).unique e
  norm_num at he
  linarith only [he]

theorem J_scale {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) :
    t*J s t = energy (s+t) - energy s := by
  rw [J_eq,← integral_const_mul,← integral_layer hs ht hd]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  change t * moment 0 0 (arg s t θ) = _
  rw [moment_f (hs.trans (arg_down ht θ)) ((arg_up ht θ).trans_lt hd)]
  rfl

theorem J_start {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) : J s 0 = f s := by
  simp [J_eq,arg,moment_f hs ht]

theorem J_int {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) :
    Integrable (fun θ => moment 0 0 (arg s t θ)) law := by
  have e := term_int 0 hs ht hd 0 0
  unfold term at e
  simpa only [pow_zero,mul_one] using e

theorem coef_eq {s : ℝ} (hs : 0 < s) (t : ℝ) :
    s*coef s t = base s t := by rw [coef,mul_div_cancel₀ _ hs.ne']

/-- Factorization of the corrected disk cost. This version also applies
when the second coordinate vanishes. -/
theorem factor {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hd : s+t < 1) :
    s*t*coef s t = energy (s+t)-energy s-energy t-c*s*(f t-1) := by
  have ht' : t < 1 := by linarith
  have h0 : energy 0 = 0 := by simp [energy,g]
  have e := J_scale (s := 0) le_rfl ht (by simpa using ht')
  rw [zero_add,h0,sub_zero] at e
  rw [mul_comm s t,mul_assoc,coef_eq hs,base,mul_sub,mul_sub,J_scale hs.le ht hd,e,
    f_decomp ht ht']
  ring

theorem reciprocal_pos {s t : ℝ} (hs : 0 < s) (hp : 0 < coef s t) :
    0 < reciprocal s t := by
  rw [reciprocal,← coef_eq hs]
  positivity

end CQC.Cover.Edge
