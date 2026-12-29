import CQC.RigidTesting

/-! Test the residual in the direction of the Jordan product at
a fixed scale. This is a consequence of the physical score laws. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch.Near
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2200000

theorem scale_prod (U V : Mat B) (c : ℝ) :
    symmProd U (c • V) = c • symmProd U V := by
  simp only [symmProd,Matrix.mul_smul,Matrix.smul_mul,smul_add]
  module

theorem selected {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    let C := redB M
    let U := centeredScore Q M
    let V := centeredScore R M
    let P := symmProd U V
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let l := 3*d z
    2*expect C (symmProd V (symmProd U P)) +
      2*(l*x)*expect C (symmProd V P) + 2*z*expect C (symmProd U P) ≤
      20*(labelCost R M + rest Q R M) +
        (60/17*square C P + square C (symmProd (shiftScore U x l) P))/20 := by
  have h := two_tests hp hi
    (scale_herm (prod_star (centered_star Q M) (centered_star R M)) (1/20))
  dsimp only at h ⊢
  simp only [scale_prod,exp_scale,square_scale] at h
  linarith only [h]

theorem eliminate {e f k u v a b p w x z l s : ℝ}
    (h0 : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : u ≤ 9*s) (hd' : v ≤ 9*s) (hl : |l| ≤ 2)
    (hr : x^2*b+z^2*a ≤ 2*s) (hcost : w ≤ 6*p+9/4*u)
    (h : 2*e+2*(l*x)*f+2*z*k ≤ 20*(3*s)+(60/17*p+w)/20)
    (he : 7/8*p ≤ e + 6*u + 1/8*v)
    (hf : -(4*(l*x)^2*b+1/4*p) ≤ 2*(l*x)*f)
    (hk : -(4*z^2*a+1/4*p) ≤ 2*z*k) : p ≤ 400*s := by
  have l2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at l2
  have h₁ := mul_le_mul_of_nonneg_right l2 (mul_nonneg (sq_nonneg x) hb)
  linarith only [h0,hd,hd',hr,hcost,h,he,hf,hk,h₁,mul_nonneg (sq_nonneg z) ha]

end CQC.Cover.Physical.Bloch.Near
#print axioms CQC.Cover.Physical.Bloch.Near.scale_prod
#print axioms CQC.Cover.Physical.Bloch.Near.selected
#print axioms CQC.Cover.Physical.Bloch.Near.eliminate
