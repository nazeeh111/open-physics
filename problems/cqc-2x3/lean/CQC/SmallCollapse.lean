import CQC.SmallOdd
import CQC.SmallLabel

/-! After translation the only linear terms are the four pairings
of the trace polynomial. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem scaled_product (U J : Mat B) (z : ℝ) :
    symmProd (z • U) J = z • symmProd U J := by
  simp only [symmProd,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem price_identity (C U V J : Mat B) (x z l g : ℝ) (hs : expect C U = 0) :
    let K := pricedTrial U J x z l g
    2*bil C V K + 2*z*expect C K - 2*l*x*z*expect C J =
    2*bil C V (symmProd U J) + 2*l*bil C (x • V) J +
    2*expect C (symmProd (z • U) J) + 2*MomentCost.c l g * bil C (x • V) (z • U) := by
  dsimp only
  have he (W : Mat B) : bil C (x • V) W = x*bil C V W := by
    rw [bil_comm,bil_scale,bil_comm]
  rw [he,he,scaled_product,pricedTrial,shift_product]
  simp only [exp_add,exp_scale,hs,bil_add,bil_scale]
  ring

theorem price_label (Q R : Setting) {M : Mat AB} (hi : Interior M)
    {J : Mat B} (hj : J.IsHermitian) (l g : ℝ) :
    let U := centeredScore Q M
    let V := centeredScore R M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let C := redB M
    let K := pricedTrial U J x z l g
    2/3*skew C (qroot C) V + (2*bil C V (symmProd U J) + 2*l*bil C (x • V) J +
      2*expect C (symmProd (z • U) J) + 2*MomentCost.c l g * bil C (x • V) (z • U)) -
      pricing C K ≤
    labelCost R M + 2*expect (imbalance R.first M) K - 2*l*x*z*expect C J := by
  have h := label_square R hi (priced_star (centered_star Q M) hj (mean (bornTable Q M))
    (mean (bornTable R M)) l g)
  have he := price_identity (redB M) (centeredScore Q M) (centeredScore R M) J
    (mean (bornTable Q M)) (mean (bornTable R M)) l g
    (score_centered Q ⟨hi.1.posSemidef,hi.2.1⟩)
  dsimp only at h he ⊢
  rw [← he]
  linarith only [h]

end CQC.Cover.Physical.Bloch
