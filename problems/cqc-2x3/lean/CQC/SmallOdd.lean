import CQC.SmallPhase
import CQC.TrialCapMatrix
import CQC.MomentCost

/-! Odd perturbation on the residual. This second use of the trial
keeps the coefficient 17/20 on the residual and preserves the entire
first-order gain. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def symmProd (U J : Mat B) := (1/2:ℝ) • (U*J+J*U)

theorem prod_star {U J : Mat B} (hu : U.IsHermitian) (hj : J.IsHermitian) :
    (symmProd U J).IsHermitian := scale_herm (symmetric_pair hu hj) _

def shiftScore (U : Mat B) (x l : ℝ) := U+(l*x) • 1

theorem shift_product (U J : Mat B) (x l : ℝ) :
    symmProd (shiftScore U x l) J = symmProd U J + (l*x) • J := by
  simp only [shiftScore,symmProd,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
  module

theorem odd_trial {Q R : Setting} (hp : unbiased Q.first R.first) {M : Mat AB}
    (hi : Interior M) {K : Mat B} (hk : K.IsHermitian) :
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let l := 3*d z
    2*expect (imbalance R.first M) (symmProd (shiftScore (centeredScore Q M) x l) K) -
      2*l*x*z*expect (redB M) K - 60/17*expect (redB M) (K*K) ≤
      17/20*rest Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have h0 : (0:Mat B).IsHermitian := by rw [IsHermitian,conjTranspose_zero]
  have h := normal_trial hp hi (scale_herm hk (-60/17)) h0
  dsimp only at h ⊢
  rw [cap_even,cap_odd] at h
  simp only [offset,smul_zero,add_zero,exp_add,exp_scale,residual,sub_exp,scale_exp,
    score_centered Q hs] at h
  rw [shift_product]
  simp only [symmProd,exp_add,exp_scale,rest,linearGain]
  linarith only [h]

def pricedTrial (U J : Mat B) (x z l g : ℝ) :=
  symmProd (shiftScore U x l) J + (MomentCost.c l g*x) • (z • U)

theorem shift_star {U : Mat B} (hu : U.IsHermitian) (x l : ℝ) :
    (shiftScore U x l).IsHermitian := by
  rw [shiftScore,IsHermitian,conjTranspose_add,conjTranspose_smul,star_trivial,
    conjTranspose_one,hu.eq]

theorem priced_star {U J : Mat B} (hu : U.IsHermitian) (hj : J.IsHermitian) (x z l g : ℝ) :
    (pricedTrial U J x z l g).IsHermitian :=
  (prod_star (shift_star hu x l) hj).add (scale_herm (scale_herm hu _) _)

theorem translated_matrix (U J : Mat B) (x z l g : ℝ) :
    symmProd (shiftScore U x l) (J-g • (z • U)) +
      (x*z*(l/3)) • U + (g*z) • (U*U+(2*x) • U) = pricedTrial U J x z l g := by
  rw [pricedTrial,shift_product,shift_product]
  simp only [symmProd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    MomentCost.c]
  module

end CQC.Cover.Physical.Bloch
