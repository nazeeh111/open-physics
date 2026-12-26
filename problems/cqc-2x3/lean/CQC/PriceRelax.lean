import CQC.TrialEstimate

/-! Increasing both matrix costs before the label observable is
chosen. The perturbations and square costs are normalized by the
weight h. The two row comparisons are separate inequalities. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def Envelopes (R : Setting) (M : Mat AB) (U J L E O : Mat B) :=
  expect (condB R.first M 0) (evenCost J L + oddCost U J L) ≤
    expect (condB R.first M 0) (E+O) ∧
  expect (condB R.first M 1) (evenCost J L - oddCost U J L) ≤
    expect (condB R.first M 1) (E-O)

theorem Envelopes.apply {R : Setting} {M : Mat AB} {U J L E O : Mat B}
    (h : Envelopes R M U J L E O) :
    expect (redB M) (evenCost J L) + expect (imbalance R.first M) (oddCost U J L) ≤
    expect (redB M) E + expect (imbalance R.first M) O := by
  obtain ⟨p,q⟩ := h
  rw [exp_add,exp_add] at p
  rw [exp_sub,exp_sub] at q
  simp only [← redB_rows R.first M,imbalance,add_exp,sub_exp]
  linarith only [p,q]

def adjusted (U V Y Z J L O : Mat B) (c h x z : ℝ) :=
  h • V - Y - Z + (h*c*x) • offset U J L z + (h*c/2) • O

theorem adjusted_star {U V Y Z J L O : Mat B}
    (hu : U.IsHermitian) (hv : V.IsHermitian) (hy : Y.IsHermitian) (hz : Z.IsHermitian)
    (hj : J.IsHermitian) (hl : L.IsHermitian) (ho : O.IsHermitian) (c h x z : ℝ) :
    (adjusted U V Y Z J L O c h x z).IsHermitian := by
  have a : (offset U J L z).IsHermitian :=
    ((scale_herm hu _).add (scale_herm hj _)).add (scale_herm hl _)
  exact ((((scale_herm hv _).sub hy).sub hz).add (scale_herm a _)).add (scale_herm ho _)

theorem relaxed_trial {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) {h : ℝ} (hh : 0 < h)
    {P p : ℝ → ℝ} (Y : ℝ → ℝ) {J L E O : Mat B}
    (hj : J.IsHermitian) (hl : L.IsHermitian) (ho : O.IsHermitian)
    (hm : Envelopes R M (centeredScore Q M) J L E O)
    (hv : Supports (79/100) h (mean (bornTable Q M)) (mean (bornTable R M)) P p) :
    let U := centeredScore Q M
    let V := centeredScore R M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let K := adjusted U V (mapped R M Y) (mapped Q M p) J L O (79/100) h x z
    h*variance (bornTable R M) - 2*expect (redB M) (V*mapped R M Y) +
      expect (redB M) (mapped Q M P) - h*(79/100)*(expect (redB M) E + z*expect (redB M) O) -
      gamma (redB M) (qroot (redB M)) K/h ≤ h*(2*Real.log 2 * defect Q R M) := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  let x := mean (bornTable Q M)
  let z := mean (bornTable R M)
  have hy : (mapped R M Y).IsHermitian := likelihood_selfadjoint _ _
  have ht : (mapped Q M p).IsHermitian := likelihood_selfadjoint _ _
  have ht1 := label_trial R hi (adjusted_star (centered_star Q M) (centered_star R M) hy ht
    hj hl ho (79/100) h x z) hh
  have hcost : expect (residual R M) O = expect (imbalance R.first M) O -
      z*expect (redB M) O := by rw [residual,sub_exp,scale_exp]
  simp only [adjusted,exp_add,exp_sub,exp_scale,residual_read R hs,residual_self R hs,hcost] at ht1
  have ht2 : -expect (redB M) E - expect (imbalance R.first M) O -
      2*x*expect (residual R M) (offset (centeredScore Q M) J L z) ≤ phaseRemainder Q R M := by
    have a := normal_trial hp hi hj hl
    dsimp only at a
    dsimp only [x,z]
    linarith only [hm.apply,a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (information_estimate hp hs hi.1) hh.le)
  exact balance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht1 ht2 (support_cost hp hi hv) hh (by norm_num)

end CQC.Cover.Physical.Bloch
