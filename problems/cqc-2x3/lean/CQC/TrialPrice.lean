import CQC.TrialForm
import CQC.TrialMoments
import CQC.ScoreLaws

/-! Pointwise evaluation of the normal trial. The full imaginary
part of the complex signal is retained. -/
noncomputable section
namespace CQC.Testing.Trial
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder

def shift (x y z r : ℝ) : ℂ := ⟨x/(1+r*z),y/(1+r*z)⟩

theorem affine_identity (x y z r a b u v q : ℝ) (h : 0 < 1+r*z) :
    2*(q+x/(1+r*z)*x+y/(1+r*z)*y) -
      ((a+2*(x/(1+r*z))*u+((x/(1+r*z))^2+(y/(1+r*z))^2)*1) +
      r*(b+2*(x/(1+r*z))*v+((x/(1+r*z))^2+(y/(1+r*z))^2)*z)) =
    2*q+(x^2+y^2)/(1+r*z) - (a+r*b) - 2*x*(u+r/(1+r*z)*(v-z*u)) := by
  field_simp
  ring

def discounted (C D N W F : Mat B) (x y z r : ℝ) :=
  2*expect (star W) F + (x^2+y^2)/(1+r*z) -
    (expect C (F*F)+r*expect D (F*F)) -
    2*x*(expect C F+r/(1+r*z)*expect N F)

theorem evaluated (C D W F : Mat B) (x y z r : ℝ) (h : 0 < 1+r*z)
    (hc : (trace C).re = 1) (hd : (trace D).re = z)
    (hx : (trace W).re = x) (hy : (trace W).im = y) :
    2*expect (star W) (F+shift x y z r • 1) -
      (expect C (scalarProduct F (shift x y z r)) +
        r * expect D (scalarProduct F (shift x y z r))) =
    discounted C D (D-z • C) W F x y z r := by
  rw [exp_star_shift]
  simp only [scalarProduct,exp_add,exp_scale,exp_one,shift,hc,hd,hx,hy,
    discounted,sub_exp,scale_exp]
  exact affine_identity _ _ _ _ _ _ _ _ _ h

end CQC.Testing.Trial

namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem interpolate (R : Setting) (M : Mat AB) (F : Mat B) (t : ℝ) :
    2*t*expect (condB R.first M 0) F + 2*(1-t)*expect (condB R.first M 1) F =
      expect (redB M) F + parameter t * expect (imbalance R.first M) F := by
  rw [← redB_rows R.first M,imbalance,add_exp,sub_exp,parameter]
  ring

theorem price_normal {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hs : State M) {F : Mat B} (hf : F.IsHermitian)
    (t : ℝ) (h : 0 < 1+parameter t * mean (bornTable R M)) :
    let x := mean (bornTable Q M)
    let y := (trace (signal Q R M)).im
    let z := mean (bornTable R M)
    trialPrice Q R M (F+shift x y z (parameter t) • 1) t =
      discounted (redB M) (imbalance R.first M) (residual R M) (signal Q R M)
        F x y z (parameter t) := by
  dsimp only
  have hc : (trace (redB M)).re = 1 := by rw [redB_trace,hs.2,Complex.one_re]
  obtain ⟨a,b⟩ := products hf (shift (mean (bornTable Q M)) (trace (signal Q R M)).im
    (mean (bornTable R M)) (parameter t))
  rw [trialPrice,a,b,sub_sub,interpolate]
  exact evaluated _ _ _ _ _ _ _ _ h hc (imbalance_mean R hs) (signal_components hp hs.1).1 rfl

end CQC.Cover.Physical.Bloch
