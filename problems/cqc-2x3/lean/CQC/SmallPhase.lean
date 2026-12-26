import CQC.TrialResult
import CQC.SmallEnsemble

/-! Actual imaginary diagonal components and the unperturbed
normal trial. Interchanging the two qubit axes can reverse the
imaginary coordinate, but leaves its square unchanged. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem other_square {X Z : Frame A} (hp : unbiased X Z) (Y : Frame B)
    {M : Mat AB} (hm : M.PosSemidef) (j : B) :
    other Z X Y M j ^ 2 = other X Z Y M j ^ 2 := by
  have h := condA_psd Y hm j
  obtain ⟨U,q,he,_⟩ := state_spectrum h
  have a := spectral_length hp h he
  have b := spectral_length (unbiased_reverse hp) h he
  rw [other,other,w,w,div_pow,div_pow]
  exact congrArg (· / mass (condA Y M j)^2) (by linarith only [a,b])

theorem signal_im {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hm : M.PosSemidef) (j : B) :
    (coordinates Q.second (signal Q R M) j j).im =
      weights Q.second M j * other R.first Q.first Q.second M j := by
  rw [signal_column,weights,other,weighted_side (unbiased_reverse hp) (condA_psd _ hm j)]
  simp [side]

theorem diagonal_shift (Q : Setting) (M : Mat AB) (a : ℂ) :
    coordinates Q.second (centeredScore Q M + a • 1) =
      diagonal (fun i => ((center Q M i : ℝ) : ℂ)+a) := by
  have he (Y : Frame B) (H : Mat B) :
      coordinates Y (H+a • 1) = coordinates Y H+a • 1 := by
    rw [coordinates,coordinates,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,isometry]
  rw [he,← mapped_id,mapped,likelihood,coordinates_inFrame]
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [diagR]
  simp [diagR,diagonal_apply,h,Matrix.one_apply]

def baseValue (Q R : Setting) (M : Mat AB) (r : ℝ) :=
  discounted (redB M) (imbalance R.first M) (residual R M) (signal Q R M)
    (centeredScore Q M) (mean (bornTable Q M)) (trace (signal Q R M)).im
      (mean (bornTable R M)) r

def linearGain (Q R : Setting) (M : Mat AB) :=
  2*mean (bornTable Q M)*mean (bornTable R M)*d (mean (bornTable R M))*
    expect (imbalance R.first M) (centeredScore Q M)

def rest (Q R : Setting) (M : Mat AB) := phaseRemainder Q R M - linearGain Q R M

theorem base_mean {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    Avg (baseValue Q R M) (phaseCost (cross Q R) M - rest Q R M) := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have hz : mean (bornTable R M)^2 < 1 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans_lt (mean_open hp hi)
  have ha := average_price (redB M) (imbalance R.first M) (residual R M) (signal Q R M)
    (centeredScore Q M) 0 0 (mean (bornTable Q M)) (trace (signal Q R M)).im hz
  have h0 (C : Mat B) : expect C 0 = 0 := by simp [Testing.expect]
  apply ha.replace
  · intro r
    simp only [swing,smul_zero,add_zero,baseValue]
  rw [rest,phaseRemainder,← mean_form Q M,← mean_form R M,slope_abs,
    signal_read hp hs,(signal_components hp hs.1).2,
    score_variance Q hs,score_centered Q hs,linearGain]
  simp only [offset,evenCost,oddCost,Matrix.mul_zero,Matrix.zero_mul,
    smul_zero,zero_add,add_zero,h0,exp_scale,residual,sub_exp,scale_exp,score_centered Q hs]
  ring

end CQC.Cover.Physical.Bloch
