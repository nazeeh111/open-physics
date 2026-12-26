import CQC.SmallStart
import CQC.SmallImaginary
import CQC.SmallOdd

/-! From entropy to the translated odd cost. The trial matrix J is
still arbitrary and Hermitian. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem shift_cost (D U J : Mat B) (x z l g : ℝ) :
    2*expect D (symmProd (shiftScore U x l) (J-g • (z • U))) +
    2*x*z*(l/3)*expect D U + 2*g*z*(expect D (U*U)+2*x*expect D U) =
    2*expect D (pricedTrial U J x z l g) := by
  rw [← translated_matrix]
  simp only [exp_add,exp_scale]
  ring

theorem entropy_cost {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (hx : |mean (bornTable Q M)| ≤ 1/5)
    (hz : |mean (bornTable R M)| ≤ 1/5) {J : Mat B} (hj : J.IsHermitian) :
    let U := centeredScore Q M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let l := 3*d z
    let g := MomentLift.gamma x z
    let J₀ := J-g • (z • U)
    labelCost R M + 2*expect (imbalance R.first M) (pricedTrial U J x z l g) -
      2*l*x*z*expect (redB M) J - 60/17*expect (redB M) (J₀*J₀) ≤
      2*Real.log 2 * defect Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  let x := mean (bornTable Q M)
  let z := mean (bornTable R M)
  let g := MomentLift.gamma x z
  have hm := small_lifted hp hi hx hz (imaginary_gain hp hi)
  have ha := odd_trial hp hi (hj.sub (scale_herm (scale_herm (centered_star Q M) z) g))
  dsimp only at ha hm ⊢
  have he : expect (redB M) (J-g • (z • centeredScore Q M)) = expect (redB M) J := by
    rw [exp_sub,exp_scale,exp_scale,score_centered Q hs,mul_zero,mul_zero,sub_zero]
  rw [he] at ha
  rw [← shift_cost]
  unfold linearGain momentCost at hm
  dsimp only [x,z,g] at ha
  linarith only [ha,hm]

end CQC.Cover.Physical.Bloch
