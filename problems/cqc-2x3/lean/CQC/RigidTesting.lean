import CQC.RigidReadout
import CQC.SmallLabel

/-! Apply the odd residual test and the binary label test with
matched perturbations. Their unknown imbalance terms cancel. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch.Near
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2300000

theorem expand_square (C U V : Mat B) :
    square C (U-V) = square C U + square C V - 2*expect C (symmProd U V) := by
  simp only [square,symmProd,exp_scale,exp_add,Matrix.sub_mul,Matrix.mul_sub,exp_sub]
  ring

theorem square_scale (C U : Mat B) (x : ℝ) :
    square C (x • U) = x^2*square C U := by
  simp only [square,Matrix.mul_smul,Matrix.smul_mul,exp_scale]
  ring

theorem lower_cross {C U V : Mat B} (hc : C.PosSemidef) (hu : U.IsHermitian)
    (hv : V.IsHermitian) (b : ℝ) :
    -(4*b^2*square C U + 1/4*square C V) ≤ 2*b*expect C (symmProd U V) := by
  have h := square_nonneg hc
    ((scale_herm hu (2*b)).sub (scale_herm hv (-1/2)))
  rw [expand_square,square_scale,square_scale] at h
  simp only [symmProd,Matrix.smul_mul,Matrix.mul_smul,exp_add,exp_scale] at h ⊢
  linarith only [h]

theorem label (R : Setting) {M : Mat AB} (hi : Interior M)
    {K : Mat B} (hk : K.IsHermitian) :
    let C := redB M
    let V := centeredScore R M
    let z := mean (bornTable R M)
    2*expect C (symmProd V K) + 2*z*expect C K - square C K ≤
      labelCost R M + 2*expect (imbalance R.first M) K := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have h := centered_label R hi ((centered_star R M).sub hk)
  have t := price_le (redB_psd hs.1) ((centered_star R M).sub hk)
  rw [pricing,expand_square,show square (redB M) (centeredScore R M) = _
    from score_variance R hs] at t
  rw [exp_sub,residual_read R hs,residual,sub_exp,scale_exp] at h
  dsimp only
  linarith only [t,h]

theorem two_tests {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) {J : Mat B} (hj : J.IsHermitian) :
    let C := redB M
    let U := centeredScore Q M
    let V := centeredScore R M
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let l := 3*d z
    2*expect C (symmProd V (symmProd U J)) +
      2*(l*x)*expect C (symmProd V J) + 2*z*expect C (symmProd U J) ≤
      labelCost R M + rest Q R M +
        (60/17*square C J + square C (symmProd (shiftScore U x l) J)) := by
  have t := label R hi (prod_star (shift_star (centered_star Q M)
    (mean (bornTable Q M)) (3*d (mean (bornTable R M)))) hj)
  have h := odd_trial hp hi hj
  dsimp only at t h ⊢
  have shift (C U V J : Mat B) (x l : ℝ) :
      expect C (symmProd V (symmProd (shiftScore U x l) J)) =
        expect C (symmProd V (symmProd U J))+(l*x)*expect C (symmProd V J) := by
    rw [shift_product]
    simp only [symmProd,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      exp_scale,exp_add]
    ring
  have sh (C U J : Mat B) (x l : ℝ) :
      expect C (symmProd (shiftScore U x l) J) =
        expect C (symmProd U J)+(l*x)*expect C J := by
    rw [shift_product,exp_add,exp_scale]
  rw [shift,sh] at t
  unfold square at t ⊢
  linarith only [t,h,rigid_residual hp hi]

end CQC.Cover.Physical.Bloch.Near
#print axioms CQC.Cover.Physical.Bloch.Near.expand_square
#print axioms CQC.Cover.Physical.Bloch.Near.square_scale
#print axioms CQC.Cover.Physical.Bloch.Near.lower_cross
#print axioms CQC.Cover.Physical.Bloch.Near.label
#print axioms CQC.Cover.Physical.Bloch.Near.two_tests
