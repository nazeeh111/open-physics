import CQC.ScaleTransfer
import CQC.BoxScores
import Mathlib.Tactic.Module

/-! The score polynomials in one trial order. Their degree-four
moments and localizing term use only the first two powers as
features in the arithmetic pairing. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def quadraticScore (a b : ℝ) (u : ℝ) := a*u+b*u^2
def quarticScore (a b c : ℝ) (u : ℝ) := u^2*(a+b*u+c*u^2)

namespace Readout
variable (D : Readout)

theorem addScore (p q : ℝ → ℝ) :
    D.atScore (fun u => p u + q u) = D.atScore p + D.atScore q := by
  have he (Y : Frame B) (H K : Mat B) :
      coordinates Y (H+K) = coordinates Y H + coordinates Y K := by
    rw [coordinates,Matrix.mul_add,Matrix.add_mul,coordinates,coordinates]
  apply coordinates_injective D.basis
  rw [he]
  simp only [atScore,likelihood,coordinates_inFrame]
  ext i j : 1
  by_cases h : i = j
  · subst j; simp [diagR]
  simp [diagR,diagonal_apply,h]

theorem mulScore (p q : ℝ → ℝ) :
    D.atScore (fun u => p u*q u) = D.atScore p * D.atScore q := by
  apply coordinates_injective D.basis
  rw [coordinates_mul]
  simp only [atScore,likelihood,coordinates_inFrame,diagR,diagonal_mul_diagonal,
    Complex.ofReal_mul]

theorem scaleScore (a : ℝ) (p : ℝ → ℝ) :
    D.atScore (fun u => a*p u) = a • D.atScore p :=
  likelihood_scale D.basis (fun i => p (D.score i)) a

theorem squareScore : D.atScore (fun u => u^2) = D.op*D.op :=
  (likelihood_square D.basis D.score).symm

theorem quadratic (a b : ℝ) :
    D.atScore (quadraticScore a b) = a • D.op + b • (D.op*D.op) := by
  unfold quadraticScore
  rw [addScore,scaleScore,scaleScore,squareScore]; rfl

theorem quartic (a b c : ℝ) :
    D.atScore (quarticScore a b c) =
      a • (D.op*D.op) + b • (D.op*(D.op*D.op)) + c • ((D.op*D.op)*(D.op*D.op)) := by
  have he : quarticScore a b c =
      fun u : ℝ => a*u^2 + b*(u*u^2) + c*(u^2*u^2) := by
    funext u; rw [quarticScore]; ring
  rw [he,addScore,addScore,scaleScore,scaleScore,scaleScore,mulScore,mulScore,
    squareScore]
  rfl

end Readout

theorem second_power (C U : Mat B) :
    Price.second C U (U*U) = expect C (U*(U*U)) := by
  have e : symmProd U (U*U) = U*(U*U) := by
    simp only [symmProd,Matrix.mul_assoc]
    module
  rw [Price.second,e]

theorem quadratic_expect (C : Mat B) (D : Readout) (a b : ℝ) :
    expect C (D.op*D.atScore (quadraticScore a b)) =
      a*square C D.op + b*Price.second C D.op (D.op*D.op) := by
  rw [D.quadratic,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,exp_add,
    exp_scale,exp_scale,second_power,square]

theorem quartic_expect (C : Mat B) (D : Readout) (a b c : ℝ) :
    expect C (D.atScore (quarticScore a b c)) =
      a*square C D.op + b*Price.second C D.op (D.op*D.op) + c*square C (D.op*D.op) := by
  rw [D.quartic,exp_add,exp_add,exp_scale,exp_scale,exp_scale,second_power,square,square]

theorem localize_expand (C U : Mat B) (x : ℝ) :
    localize C U x = (1-x^2)*square C U - 2*x*Price.second C U (U*U) -
      square C (U*U) := by
  have he : (U*U)*(1-expanded U x*expanded U x) =
      (1-x^2) • (U*U) - (2*x) • (U*(U*U)) - (U*U)*(U*U) := by
    simp only [expanded,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
    module
  rw [localize,he,exp_sub,exp_sub,exp_scale,exp_scale,second_power,square,square]

end CQC.Cover.Boxes
