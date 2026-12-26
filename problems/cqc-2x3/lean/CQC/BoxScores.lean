import CQC.BoxReadout
import CQC.SmallMagnitude

/-! The measured score is a contraction after its original mean
is restored. In the bounded comparison both localizing terms are
nonnegative, including at extremal score values. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open scoped Matrix ComplexOrder

def expanded (H : Mat B) (x : ℝ) := H + x • (1:Mat B)

def localize (C H : Mat B) (x : ℝ) :=
  expect C ((H*H)*(1-expanded H x*expanded H x))

namespace Readout

theorem translate (D : Readout) (x : ℝ) :
    expanded D.op x = likelihood D.basis (fun i => D.score i + x) := by
  have he (Y : Frame B) (H : Mat B) :
      coordinates Y (H+x • 1) = coordinates Y H+x • 1 := by
    rw [coordinates,coordinates,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,isometry]
  apply coordinates_injective D.basis
  rw [expanded,he,op,atScore,likelihood,likelihood,coordinates_inFrame,coordinates_inFrame]
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [diagR,Complex.real_smul]
  simp [diagR,diagonal_apply,h,Matrix.one_apply]

theorem contraction (D : Readout) {x : ℝ} (h : ∀ i, |D.score i+x| ≤ 1) :
    Size (expanded D.op x) 1 := by
  rw [translate]
  exact Size.likelihood_bound _ h

theorem centered_bound (D : Readout) {x : ℝ} (h : ∀ i, |D.score i+x| ≤ 1)
    (hx : 0 ≤ x) : Size D.op (1+x) := by
  have ha := (D.contraction h).add (Size.one.scale (-x))
  rw [abs_neg,abs_of_nonneg hx,expanded,neg_smul,add_neg_cancel_right,mul_one] at ha
  exact ha

theorem localized (D : Readout) {C : Mat B} (hc : C.PosSemidef)
    {x : ℝ} (hx : ∀ i, |D.score i+x| ≤ 1) : 0 ≤ localize C D.op x := by
  have e : (D.op*D.op)*(1-expanded D.op x*expanded D.op x) =
      likelihood D.basis (fun i => (D.score i)^2*(1-(D.score i+x)^2)) := by
    rw [translate,op,atScore,likelihood_square,likelihood_square]
    apply coordinates_injective D.basis
    have hs (Y : Frame B) (N : Mat B) :
        coordinates Y (1-N) = 1 - coordinates Y N := by
      rw [coordinates,coordinates,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,isometry]
    rw [coordinates_mul,hs,likelihood,likelihood,likelihood,coordinates_inFrame,
      coordinates_inFrame,coordinates_inFrame,Matrix.mul_sub,Matrix.mul_one,diagR,diagR,
      diagonal_mul_diagonal]
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp [diagR]; ring
    simp [diagR,diagonal_apply,h]
  rw [localize,e,likelihood_expectation]
  refine sum_nonneg fun i _ => mul_nonneg (observed_nonneg _ hc i)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_))
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2

end Readout
end CQC.Cover.Boxes
