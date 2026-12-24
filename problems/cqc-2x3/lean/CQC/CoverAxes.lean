import CQC.CoverState
import Mathlib.Tactic.FinCases

/-! The two qubit biases lie in the disk. The calculation uses only the
squared moduli of the transition entries. It neither chooses Bloch
axes nor assumes real eigenvectors. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix
open scoped Matrix ComplexOrder

def signs : Mat A := diagonal (fun i : A => if i = 0 then 1 else -1)

def axis (U : Frame A) : Mat A := (U : Mat A) * signs * star (U : Mat A)

def bias (M : Mat A) (U : Frame A) : ℝ := (trace (M * axis U)).re

theorem signs_star : star signs = signs := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [signs, star_eq_conjTranspose, diagonal_apply]

theorem signs_square : signs * signs = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [signs, diagonal_mul, diagonal_apply, Matrix.one_apply]

theorem axis_hermitian (U : Frame A) : (axis U).IsHermitian := by
  change star (axis U) = axis U
  rw [axis, Matrix.star_mul, Matrix.star_mul, star_star, signs_star, Matrix.mul_assoc]

theorem axis_trace (U : Frame A) : trace (axis U) = 0 := by
  rw [axis, trace_mul_cycle, isometry, one_mul]
  rw [signs, trace_diagonal, Fin.sum_univ_two]
  simp

theorem axis_square (U : Frame A) : axis U * axis U = 1 := by
  simp only [axis, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (U : Mat A)), isometry, one_mul, ← Matrix.mul_assoc signs,
    signs_square, one_mul, onto]

theorem zero_diagonal {U V : Frame A} (h : unbiased U V) (i : A) :
    (star (U : Mat A) * axis V * (U : Mat A)) i i = 0 := by
  let C := star (U : Mat A) * (V : Mat A)
  have hc : star (U : Mat A) * axis V * (U : Mat A) = C * signs * star C := by
    dsimp [C,axis]
    rw [Matrix.star_mul, star_star]
    simp only [Matrix.mul_assoc]
  have hn (j : A) : C i j * star (C i j) = ((1/2:ℝ):ℂ) := by
    rw [show C i j * star (C i j) = _ from Complex.mul_conj (C i j)]
    exact congrArg Complex.ofReal (by simpa [A,C] using h i j)
  rw [hc, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [signs, Matrix.mul_diagonal, star_eq_conjTranspose, conjTranspose_apply]
  simp only [if_true, show (1:A) ≠ 0 by decide, if_false, mul_one, mul_neg_one, neg_mul]
  rw [hn, hn, add_neg_cancel]

theorem axis_cross {U V : Frame A} (h : unbiased U V) :
    trace (axis U * axis V) = 0 := by
  have e : trace (axis U * axis V) =
      trace (signs * (star (U : Mat A) * axis V * (U : Mat A))) := by
    unfold axis
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (U : Mat A)]
    simp only [Matrix.mul_assoc]
  rw [e]
  unfold trace
  apply Finset.sum_eq_zero
  intro i _
  simp only [diag_apply, signs, diagonal_mul, zero_diagonal h, mul_zero]

theorem purity {S : Mat A} (h : S.PosDef) (hn : trace S = 1) :
    (trace (S*S)).re < 1 := by
  have a : trace (S * S) + 2 * S.det = (trace S)^2 := by
    simp only [Matrix.det_fin_two, trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hn, one_pow] at a
  have e := congrArg Complex.re a
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.one_re, zero_mul, sub_zero] at e
  have b := (Complex.lt_def.mp h.det_pos).1
  norm_num at e b
  linarith

theorem trace_square_nonneg {H : Mat A} (h : H.IsHermitian) : 0 ≤ (trace (H*H)).re := by
  have q := Matrix.posSemidef_conjTranspose_mul_self H
  rw [h.eq] at q
  rw [trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have e := q.2 (Pi.single i 1)
  simp only [mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul,
    transpose_apply] at e
  exact (Complex.le_def.mp e).1

theorem hs_remainder {S X Z : Mat A} (hn : trace S = 1)
    (hX : X.IsHermitian) (hZ : Z.IsHermitian) (hS : S.IsHermitian)
    (hx : trace X = 0) (hz : trace Z = 0)
    (hx2 : X*X = 1) (hz2 : Z*Z = 1) (hc : trace (X*Z) = 0) :
    1 + (trace (S * X)).re^2 + (trace (S * Z)).re^2 ≤ 2*(trace (S*S)).re := by
  let x := (trace (S * X)).re
  let z := (trace (S * Z)).re
  let H := (2:ℝ) • S - 1 - x • X - z • Z
  have hh : H.IsHermitian := by
    unfold IsHermitian H
    simp only [conjTranspose_sub, conjTranspose_smul, star_trivial, hS.eq, hX.eq,
      hZ.eq, conjTranspose_one]
  have e := trace_square_nonneg hh
  have hc' : trace (Z*X) = 0 := by rw [trace_mul_comm,hc]
  have hdim : trace (1 : Mat A) = 2 := by norm_num [A]
  dsimp only [H] at e
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hx2, hz2, trace_sub, trace_smul, hn,
    trace_mul_comm X S, trace_mul_comm Z S, hc, hc', hx, hz, hdim, Complex.sub_re,
    Complex.smul_re, Complex.zero_re, Complex.one_re, smul_eq_mul] at e
  norm_num at e
  dsimp only [x,z] at e
  linarith only [e]

theorem open_disk {S : Mat A} (h : S.PosDef) (hn : trace S = 1)
    {U V : Frame A} (huv : unbiased U V) :
    bias S U ^ 2 + bias S V ^ 2 < 1 := by
  have a := hs_remainder hn (axis_hermitian U) (axis_hermitian V) h.1 (axis_trace U)
    (axis_trace V) (axis_square U) (axis_square V) (axis_cross huv)
  unfold bias
  linarith only [a,purity h hn]

end CQC.Cover.Physical
