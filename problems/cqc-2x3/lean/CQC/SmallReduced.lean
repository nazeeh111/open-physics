import CQC.SmallCorners
import CQC.SmallOrder

/-! Both measurement orders and the two skew-information budgets.
The four scalar parameters are computed from the signed biases. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem skew_budget (Q R : Setting) {M : Mat AB} (hi : Interior M)
    (hx : |mean (bornTable Q M)| ≤ 1/5) (hz : |mean (bornTable R M)| ≤ 1/5) :
    let C := redB M
    let U := centeredScore Q M
    let V := centeredScore R M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    485/100*crossedPrice C U V x z + 99/1000*tracePrice C U V ≤
      (1/3-MomentCost.skewCharge/2)*(skewAt C U + skewAt C V) := by
  have h (S : Setting) (ha : |mean (bornTable S M)| ≤ 1/5) :
      mean (bornTable S M)^2 ≤ 1/25 := by
    have b := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rwa [sq_abs,show (1/5:ℝ)^2 = 1/25 by norm_num] at b
  have hu : 0 ≤ skewAt (redB M) (centeredScore Q M) :=
    sk_nonneg (redB_psd hi.1.posSemidef) (centered_star Q M)
  have hv : 0 ≤ skewAt (redB M) (centeredScore R M) :=
    sk_nonneg (redB_psd hi.1.posSemidef) (centered_star R M)
  dsimp only
  apply MomentCost.skew (add_nonneg hu hv)
  · unfold crossedPrice
    linarith only [mul_le_mul_of_nonneg_right (h Q hx) hv,mul_le_mul_of_nonneg_right (h R hz) hu]
  unfold tracePrice
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (score_trace_bound R hi hz) hu)
    (mul_le_mul_of_nonneg_right (score_trace_bound Q hi hx) hv)

theorem reduce_square {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    pairedPrice (redB M) (centeredScore Q M) (centeredScore R M) x z
      (3*d z) (MomentLift.gamma x z) (3*d x) (MomentLift.gamma z x) ≤
      2*Real.log 2 * defect Q R M := by
  have a := small_order hp hi hx hz
  have b := small_order (unbiased_reverse hp) hi hz hx
  have c := skew_budget Q R hi hx hz
  have he : defect R Q M = defect Q R M := by rw [defect,defect,add_comm]
  dsimp only at a b c ⊢
  rw [he] at b
  unfold skewAt at c
  unfold pairedPrice
  linarith only [a,b,c]

theorem score_price (Q R : Setting) {M : Mat AB} (hs : State M) :
    scorePrice (redB M) (centeredScore Q M) (centeredScore R M)
      (mean (bornTable Q M)) (mean (bornTable R M)) = reserve Q R M := by
  rw [scorePrice,square,square,score_variance Q hs,score_variance R hs,reserve,add_comm]

theorem square_from_checks (h : SmallChecks) {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    1/4000*reserve Q R M ≤ Real.log 2 * defect Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have b := compare_box h hp hs (mean (bornTable Q M)) (mean (bornTable R M))
    (params_box hp.1 hi hx hz).1 (params_box (unbiased_reverse hp.1) hi hz hx).1
  have he := b.trans (reduce_square hp.1 hi hx hz)
  rw [score_price Q R hs] at he
  linarith only [he]

end CQC.Cover.Physical.Bloch
