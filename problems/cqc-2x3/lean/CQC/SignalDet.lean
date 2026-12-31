import CQC.SignalSlope
import CQC.SignalModel

/-! Real shifted eigenvalue products come from complex determinants.
The comparison below has actual joint matrices as its inputs. -/
noncomputable section
namespace CQC.TwoSignals.Shift
open CQC.Entropy CQC.Cover.Physical Matrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 5800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def shifted (M : Mat ι) (t : ℝ) := det ((t : ℂ) • (1 : Mat ι) + M)

theorem shift_det {M : Mat ι} (h : M.IsHermitian) (t : ℝ) :
    shifted M t = (poly h.eigenvalues t : ℂ) := by
  let U : Mat ι := h.eigenvectorUnitary
  let l := h.eigenvalues
  have res : star U * M * U = diagR l := canonical h
  have e : star U * ((t:ℂ) • (1 : Mat ι) + M) * U = diagR (fun i => t+l i) := by
    rw [Matrix.mul_add,Matrix.add_mul,res,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show star U * U = 1 from isometry h.eigenvectorUnitary]
    ext i j : 1
    by_cases eq : i = j <;>
      simp [diagR,Matrix.one_apply,diagonal_apply,eq]
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm (det (star U)),mul_assoc,← Matrix.det_mul,
    show star U * U = 1 from isometry h.eigenvectorUnitary,Matrix.det_one,mul_one] at d
  rw [shifted,d,diagR,Matrix.det_diagonal,poly]
  simp [l,Complex.ofReal_prod]

theorem spectral_total {M : Mat ι} (h : M.IsHermitian) :
    ∑ i, h.eigenvalues i = (trace M).re := by
  rw [← observed_spectrum (canonical h),observed_total]

/-- A finite comparison of positive translates suffices, so a singular
state needs neither an inverse nor a separate full rank assumption. -/
theorem matrices {M N : Mat AB} (hm : State M) (hn : State N)
    (bob : redB N = redB M) {δ : ℝ} (hd : 0 ≤ δ)
    (cert : ∀ t : ℝ, 0 < t → ∃ A B S T : ℝ,
      shifted (redA M) t = (A : ℂ) ∧ shifted (redA N) t = (B : ℂ) ∧
      shifted M t = (S : ℂ) ∧ shifted N t = (T : ℂ) ∧
      B = A+δ ∧ T = S+t^4*δ/3 ∧ t^4*A ≤ S ∧ B ≤ (t+1/2)^2) :
    constant*δ ≤ quantum N - quantum M := by
  have m := hm.1
  have n := hn.1
  have a := redA_psd m
  have b := redA_psd n
  have k := entropy_contrast a.eigenvalues_nonneg b.eigenvalues_nonneg m.eigenvalues_nonneg
    n.eigenvalues_nonneg (by rw [spectral_total,spectral_total,redA_trace,redA_trace,hm.2,hn.2])
    (by rw [spectral_total,spectral_total,hm.2,hn.2]) hd
  have e : 4*δ/3 ≤
      CQC.Entropy.entropy b.isHermitian.eigenvalues - CQC.Entropy.entropy a.isHermitian.eigenvalues -
      (CQC.Entropy.entropy n.isHermitian.eigenvalues - CQC.Entropy.entropy m.isHermitian.eigenvalues) := by
    apply k
    intro t ht
    obtain ⟨A,B,S,T,ia,ib,im,inn,r⟩ := cert t ht
    rw [shift_det a.isHermitian] at ia
    rw [shift_det b.isHermitian] at ib
    rw [shift_det m.isHermitian] at im
    rw [shift_det n.isHermitian] at inn
    rwa [Complex.ofReal_injective ia,Complex.ofReal_injective ib,
      Complex.ofReal_injective im,Complex.ofReal_injective inn]
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [quantum,quantum,bob,entropy_eq a.isHermitian (canonical a.isHermitian),
    entropy_eq b.isHermitian (canonical b.isHermitian),entropy_eq m.isHermitian (canonical m.isHermitian),
    entropy_eq n.isHermitian (canonical n.isHermitian)]
  unfold bits constant
  have j := div_le_div_of_nonneg_right e hl.le
  convert j using 1 <;> ring

end CQC.TwoSignals.Shift
#print axioms CQC.TwoSignals.Shift.shift_det
#print axioms CQC.TwoSignals.Shift.spectral_total
#print axioms CQC.TwoSignals.Shift.matrices
