import CQC.TrialIntegrate
import CQC.TrialPhase
import CQC.TestDecomposition

/-! An integrated trial inequality in the original qutrit basis.
The choice of phase makes the real part of each retained diagonal
entry the measured qubit score times its column probability. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix MeasureTheory CQC.Testing
open scoped Matrix ComplexOrder ComplexConjugate

def signal (Q R : Setting) (M : Mat AB) :=
  (2*phaseUnit Q.first R.first) • inFrame Q.second
    (part (coordinates (basisPair (cross Q R)) M) 0 1)

def trialPrice (Q R : Setting) (M : Mat AB) (H : Mat B) (t : ℝ) :=
  2*expect (star (signal Q R M)) H -
    2*t*expect (condB R.first M 0) (H*star H) -
    2*(1-t)*expect (condB R.first M 1) (star H*H)

theorem actual_price {Q R : Setting} (hp : unbiased Q.first R.first)
    (M : Mat AB) (H : Mat B) (t : ℝ) :
    trialPrice Q R M H t = 2*halfPrice (coordinates (basisPair (cross Q R)) M)
      (rotated Q.second (phaseUnit Q.first R.first) H) t := by
  have e (i : A) : part (coordinates (basisPair (cross Q R)) M) i i =
      coordinates Q.second (condB R.first M i) := (condB_coordinates (cross Q R) M i).symm
  obtain ⟨a,b⟩ := rotated_products (phase_unit hp) Q.second H
  rw [trialPrice,signal,rotated_pair,halfPrice,a,b,e,e,expect_coord,expect_coord]
  ring

theorem phase_trial {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hm : M.PosDef) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ H : Mat B, f t ≤ trialPrice Q R M H t) :
    (∫ t in (0:ℝ)..1, f t) ≤ phaseCost (cross Q R) M := by
  apply folded_trial (frame_pd (basisPair (cross Q R)) hm) hf
  intro t ht
  obtain ⟨H,hH⟩ := h t ht
  exact ⟨_,hH.trans_eq (actual_price hp M H t)⟩

theorem signal_column (Q R : Setting) (M : Mat AB) (j : B) :
    coordinates Q.second (signal Q R M) j j =
    2*off R.first Q.first (condA Q.second M j) := by
  have e (a : ℂ) (K : Mat B) : coordinates Q.second (a • inFrame Q.second K) = a • K := by
    rw [coordinates,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (a • ·) (coordinates_inFrame Q.second K)
  have hs : coordinates R.first (condA Q.second M j) =
      slab colsAB (basisPair (cross Q R)) M j := condA_coordinates (cross Q R) M j
  rw [signal,e,smul_apply,smul_eq_mul,off,hs,phaseUnit]
  change 2*_ * coordinates (basisPair (cross Q R)) M (0,j) (1,j) =
    2*(coordinates (basisPair (cross Q R)) M (0,j) (1,j) * _)
  ring

theorem signal_mean {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hm : M.PosSemidef) (j : B) :
    observed Q.second (signal Q R M) j = weights Q.second M j * scores Q.first Q.second M j := by
  rw [observed,signal_column,weights,scores,weighted_pol _ (condA_psd _ hm j),
    pol_other (unbiased_reverse hp) (condA_psd _ hm j)]
  simp

theorem signal_sum (Q R : Setting) (M : Mat AB) :
    trace (signal Q R M) = 2*off R.first Q.first (redA M) := by
  rw [← trace_coordinates Q.second,trace]
  simp only [diag_apply,signal_column,off,← Finset.mul_sum,← Finset.sum_mul,
    ← Matrix.sum_apply,← coordinates_sum,condA_total]

theorem signal_components {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hm : M.PosSemidef) :
    (trace (signal Q R M)).re = Boundary.mean (bornTable Q M) ∧
    (trace (signal Q R M)).im^2 = side Q.first R.first (redA M)^2 := by
  rw [signal_sum,mean_form,pol_other (unbiased_reverse hp) (redA_psd hm)]
  obtain ⟨U,d,h,_⟩ := state_spectrum (redA_psd hm)
  have a := spectral_length hp (redA_psd hm) h
  have b := spectral_length (unbiased_reverse hp) (redA_psd hm) h
  have e : side R.first Q.first (redA M)^2 = side Q.first R.first (redA M)^2 := by
    linarith only [a,b]
  rw [← e]
  simp [side]

end CQC.Cover.Physical.Bloch
