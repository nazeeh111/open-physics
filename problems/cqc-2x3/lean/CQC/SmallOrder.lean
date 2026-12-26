import CQC.SmallMagnitude
import CQC.SmallJordan
import CQC.SmallCost
import CQC.SmallCollapse
import CQC.SmallSlopeBox

/-! One order of the small-square trace estimate, with signed
uncentered means and separate parameter choices for the two orders. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem charge_form {Q R : Setting} {M : Mat AB} (hi : Interior M)
    (hx : |mean (bornTable Q M)| ≤ 1/5) (hz : |mean (bornTable R M)| ≤ 1/5)
    {l g : ℝ} (hb : MomentCost.box l g) (hg : mean (bornTable Q M)^2/5 ≤ g) :
    let U := centeredScore Q M
    let V := centeredScore R M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let C := redB M
    let J := testJ U V x z
    pricing C (pricedTrial U J x z l g) ≤
      7/5*square C J + MomentCost.fee g*square C (z • U) +
        MomentCost.skewCharge * skew C (qroot C) U :=
  jordan_charge (redB_psd hi.1.posSemidef) (centered_star Q M)
    (test_star (centered_star Q M) (centered_star R M) _ _) hb hg
    (shift_size Q hi.1.posSemidef hx hb) (test_size Q R hi.1.posSemidef hx hz)

theorem small_order {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) :
    let C := redB M
    let U := centeredScore Q M
    let V := centeredScore R M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let l := 3*d z
    let g := MomentLift.gamma x z
    smallPhi C U V x z l g + 2/3*skew C (qroot C) V -
      MomentCost.skewCharge * skew C (qroot C) U ≤
        2*Real.log 2 * defect Q R M := by
  have hj := test_star (centered_star Q M) (centered_star R M)
    (mean (bornTable Q M)) (mean (bornTable R M))
  obtain ⟨hb,hg⟩ := params_box hp hi hx hz
  have ha := entropy_cost hp hi hx hz hj
  have ht := price_label Q R hi hj (3*d (mean (bornTable R M)))
    (MomentLift.gamma (mean (bornTable Q M)) (mean (bornTable R M)))
  have hc := charge_form (Q := Q) (R := R) hi hx hz hb hg
  dsimp only at ha ht hc ⊢
  simp only [smallPhi,square] at hc ⊢
  linarith only [ha,ht,hc]

end CQC.Cover.Physical.Bloch
