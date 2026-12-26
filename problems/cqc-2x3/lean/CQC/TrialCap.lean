import CQC.TrialCapMatrix
import CQC.TrialLinear
import CQC.TrialEstimate

/-! Signed large-bias trial. In this convention the first setting
is the one with the larger absolute bias in the application. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem cap_trial {Q R : Setting} (hp : unbiased Q.first R.first) {M : Mat AB}
    (hi : Interior M) (p k j : ℝ)
    (hv :
      let x := mean (bornTable Q M)
      let z := mean (bornTable R M)
      ∃ l m : ℝ, ∀ u v : ℝ, u^2+v^2 < 1 →
        corrected (79/100) x z + l*(u-x) + m*(v-z) +
          2*p*(u-x)*(v-z) + k*(u-x)^2 ≤ corrected (79/100) u v) :
    let U := centeredScore Q M
    let V := centeredScore R M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let c : ℝ := 79/100
    (1-c*j^2/3)*variance (bornTable R M) + k*variance (bornTable Q M) -
      (c*j*z/3)*expect (redB M) (U*V+V*U) -
      gamma (redB M) (qroot (redB M))
        ((1+c*x*d z*j) • V + (-p-c*x*z*d z) • U + (c*j/6) • (U*V+V*U))
      ≤ 2*Real.log 2 * defect Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have hsupp : Supports (79/100) 1 (mean (bornTable Q M)) (mean (bornTable R M))
      (fun s => k*s^2) (fun s => p*s) := by
    obtain ⟨l,m,h⟩ := hv
    refine ⟨l,m,fun u v he => ?_⟩
    linarith only [h u v he]
  have hj := scale_herm (centered_star R M) j
  have hl : (0:Mat B).IsHermitian := by rw [IsHermitian,conjTranspose_zero]
  have ht := weighted_trial hp hi (by norm_num : (0:ℝ) < 1) (fun _ => 0) hj hl hsupp
  dsimp only at ht ⊢
  rw [mapped_zero,mapped_quadratic,mapped_linear,cap_chosen,cap_even,cap_odd,
    Matrix.mul_zero,show expect (redB M) 0 = 0 by simp [Testing.expect],
    exp_scale,score_variance Q hs,score_variance R hs] at ht
  linarith only [ht]

end CQC.Cover.Physical.Bloch
