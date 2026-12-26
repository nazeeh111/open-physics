import CQC.TrialBound
import CQC.TestBinary

/-! Return the variational formula to the original qutrit frame.
The scalar factor is a unit complex phase, not a choice of real
coordinates for the density operator. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing
open scoped Matrix ComplexOrder ComplexConjugate

def phaseUnit (X Z : Frame A) := coordinates Z (axis X) 1 0

def rotated (Y : Frame B) (a : ℂ) (H : Mat B) := conj a • coordinates Y H

theorem phase_unit {X Z : Frame A} (h : unbiased X Z) :
    phaseUnit X Z * conj (phaseUnit X Z) = 1 := by
  rw [phaseUnit,Complex.mul_conj,phase (unbiased_reverse h),Complex.ofReal_one]

theorem expect_coord (Y : Frame B) (K H : Mat B) :
    expect (coordinates Y K) (coordinates Y H) = expect K H := by
  rw [Testing.expect,← coordinates_mul,trace_coordinates]
  rfl

theorem rotated_products {a : ℂ} (ha : a*conj a = 1) (Y : Frame B) (H : Mat B) :
    rotated Y a H * star (rotated Y a H) = coordinates Y (H*star H) ∧
    star (rotated Y a H) * rotated Y a H = coordinates Y (star H*H) := by
  have e : conj a * a = 1 := by rw [mul_comm,ha]
  simp only [rotated,star_smul,Complex.star_def,starRingEnd_self_apply,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,e,ha,one_smul,coordinates_mul,
    Trial.coordinates_star,and_self]

theorem rotated_pair (a : ℂ) (Y : Frame B) (K H : Mat B) :
    expect (star ((2*a) • inFrame Y K)) H = 2*expect (star K) (rotated Y a H) := by
  have he : coordinates Y ((2*a) • inFrame Y K) = (2*a) • K := by
    rw [coordinates,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg ((2*a) • ·) (coordinates_inFrame Y K)
  rw [← expect_coord Y,Trial.coordinates_star,he,star_smul,rotated]
  simp only [Testing.expect,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Complex.star_def,map_mul,map_ofNat,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,
    Complex.im_ofNat]
  ring

end CQC.Cover.Physical.Bloch
