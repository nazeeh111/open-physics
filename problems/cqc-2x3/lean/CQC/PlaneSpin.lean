import CQC.CoverCoordinates
import CQC.CoverAxes

/-! Bloch coordinates in a pair of arbitrary unbiased frames. The last
coordinate is computed from the phase of the second observable in the
first frame. We work with subnormalized blocks throughout. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

def mass (M : Mat A) := (trace M).re

def pol (X : Frame A) (M : Mat A) := observed X M 0 - observed X M 1

def off (X Z : Frame A) (M : Mat A) :=
  coordinates X M 0 1 * coordinates X (axis Z) 1 0

def side (X Z : Frame A) (M : Mat A) := 2 * (off X Z M).im

theorem trace_coord (X : Frame A) (M : Mat A) : trace (coordinates X M) = trace M := by
  rw [coordinates, trace_mul_cycle, onto, one_mul]

theorem pol_eq (X : Frame A) (M : Mat A) : pol X M = bias M X := by
  have h : trace (M*axis X) = trace (coordinates X M * signs) := by
    unfold coordinates axis
    rw [← Matrix.mul_assoc M, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [bias,h,pol,trace,Fin.sum_univ_two]
  simp [diag_apply, signs, observed, sub_eq_add_neg]

theorem mass_eq (X : Frame A) (M : Mat A) : mass M = observed X M 0 + observed X M 1 := by
  rw [mass,← observed_total X,Fin.sum_univ_two]

theorem coord_star (X : Frame A) {M : Mat A} (h : M.IsHermitian) :
    (coordinates X M).IsHermitian := by
  change star (coordinates X M) = coordinates X M
  have hm : star M = M := h
  rw [coordinates, Matrix.star_mul, Matrix.star_mul, star_star, hm, Matrix.mul_assoc]

theorem phase {X Z : Frame A} (h : unbiased X Z) :
    Complex.normSq (coordinates X (axis Z) 1 0) = 1 := by
  have a : coordinates X (axis Z) * coordinates X (axis Z) = 1 := by
    rw [← coordinates_mul,axis_square,coordinates,Matrix.mul_one,isometry]
  have b := congrArg (fun N : Mat A => N 1 1) a
  have c : coordinates X (axis Z) 1 1 = 0 := zero_diagonal h _
  have d : conj (coordinates X (axis Z) 1 0) = coordinates X (axis Z) 0 1 :=
    (coord_star X (axis_hermitian Z)).apply 0 1
  dsimp only at b
  rw [Matrix.mul_apply, Fin.sum_univ_two,c,zero_mul,add_zero,← d,Complex.mul_conj,
    Matrix.one_apply_eq] at b
  exact_mod_cast b

theorem pol_other {X Z : Frame A} (h : unbiased X Z) {M : Mat A} (hm : M.PosSemidef) :
    pol Z M = 2 * (off X Z M).re := by
  have a : coordinates X (axis Z) 0 0 = 0 := zero_diagonal h _
  have b : coordinates X (axis Z) 1 1 = 0 := zero_diagonal h _
  have c : conj (coordinates X M 0 1) = coordinates X M 1 0 :=
    (coordinates_psd X hm).isHermitian.apply 1 0
  have d : conj (coordinates X (axis Z) 1 0) = coordinates X (axis Z) 0 1 :=
    (coord_star X (axis_hermitian Z)).apply 0 1
  rw [pol_eq, bias, ← trace_coord X, coordinates_mul, trace, Fin.sum_univ_two]
  simp only [diag_apply,Matrix.mul_apply,Fin.sum_univ_two,a,b,mul_zero,zero_add,add_zero,
    ← c, ← d, ← map_mul,Complex.add_re,Complex.conj_re,off]
  ring

theorem purity_coord (X : Frame A) {M : Mat A} (h : M.PosSemidef) :
    2*(trace (M*M)).re = (mass M)^2 + (pol X M)^2 +
      4 * Complex.normSq (coordinates X M 0 1) := by
  have c : conj (coordinates X M 0 1) = coordinates X M 1 0 :=
    (coordinates_psd X h).isHermitian.apply 1 0
  rw [← trace_coord X, coordinates_mul, trace, Fin.sum_univ_two,
    mass_eq X,pol]
  simp only [diag_apply, Matrix.mul_apply,Fin.sum_univ_two,← c,← observed_real X h,
    Complex.mul_re, Complex.add_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.normSq_apply]
  ring

theorem spectral_length {X Z : Frame A} (hp : unbiased X Z) {M : Mat A}
    (hm : M.PosSemidef) {U : Frame A} {d : A → ℝ} (hd : Resolves M U d) :
    pol X M ^ 2 + pol Z M ^ 2 + side X Z M ^ 2 = (d 0 - d 1)^2 := by
  have h := purity_coord U hm
  have h0 : coordinates U M 0 1 = 0 := by
    rw [show coordinates U M = _ from hd]
    simp [diagR,diagonal_apply]
  rw [h0,map_zero,mul_zero,add_zero,pol,observed_spectrum hd] at h
  have a : Complex.normSq (off X Z M) = Complex.normSq (coordinates X M 0 1) := by
    rw [off,map_mul,phase hp,mul_one]
  rw [Complex.normSq_apply] at a
  rw [side,pol_other hp hm]
  linarith only [h, a, purity_coord X hm]

end CQC.Cover.Physical.Bloch
