import CQC.TestEnergy
import CQC.CoverReadout
import CQC.Tradeoff

/-! The inverse-logarithmic-mean form in the entropy estimate has a
variational lower bound in terms of an actual Hermitian matrix.
All three terms of the comparison are traces in the original basis. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def expect (C H : Mat ι) := (trace (C*H)).re

def skew (C T H : Mat ι) := expect C (H*H) - (trace (T*H*T*H)).re

def gamma (C T H : Mat ι) := expect C (H*H) - 2/3*skew C T H

theorem paired_coordinates (U : Frame ι) {L : Mat ι} (hl : L.IsHermitian) (H : Mat ι) :
    Fisher.paired (coordinates U L) (coordinates U H) = expect L H := by
  have h : (coordinates U L).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ hl
  rw [expect,← trace_coordinates U,coordinates_mul,trace,Complex.re_sum,Fisher.paired,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  exact sum_congr rfl fun j _ => by
    rw [show conj (coordinates U L j i) = coordinates U L i j from h.apply _ _]

theorem likelihood_expectation (D : Frame ι) (e : ι → ℝ) (L : Mat ι) :
    expect L (likelihood D e) = ∑ i, observed D L i * e i := by
  rw [expect,← trace_coordinates D,coordinates_mul,likelihood,coordinates_inFrame,
    trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [observed,diag_apply,diagR,mul_diagonal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem diag_square (d : ι → ℝ) {X : Mat ι} (hx : X.IsHermitian) :
    (trace (diagR d*(X*X))).re = ∑ i, ∑ j, d i * ‖X i j‖^2 := by
  rw [trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,diagR,diagonal_mul,Matrix.mul_apply,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : conj (X i j) = X j i := hx.apply j i
  rw [← e,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

omit [DecidableEq ι] in
theorem arithmetic_eq (d : ι → ℝ) {X : Mat ι} (hx : X.IsHermitian) :
    Fisher.arithmetic d X = ∑ i, ∑ j, d i*‖X i j‖^2 := by
  have h : (∑ i, ∑ j, d j * ‖X i j‖^2) = ∑ i, ∑ j, d i * ‖X i j‖^2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have e : conj (X i j) = X j i := hx.apply j i
    rw [← e,RCLike.norm_conj]
  unfold Fisher.arithmetic
  simp only [← sum_div,add_mul,sum_add_distrib]
  rw [h]
  ring

theorem sqrt_square (d : ι → ℝ) {X : Mat ι} (hx : X.IsHermitian) :
    let D := diagR (fun i => Real.sqrt (d i))
    (trace (D * X * D * X)).re = Tradeoff.midpoint d X := by
  intro D
  rw [trace,Complex.re_sum,Tradeoff.midpoint]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : conj (X i j) = X j i := hx.apply j i
  have h (s t : ℝ) : (s:ℂ)*X i j*(t:ℂ)*X j i = ↑(s*t*‖X i j‖^2) := by
    rw [← e,← Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_mul,
      ← Complex.mul_conj]
    ring
  rw [show (D * X * D) i j = (Real.sqrt (d i) : ℂ)*X i j*↑(Real.sqrt (d j)) by
      rw [show D = diagR (fun i => Real.sqrt (d i)) from rfl,diagR,mul_diagonal,diagonal_mul],
    h,Complex.ofReal_re]

theorem simpson_matrix {C T H : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (hc : C.PosDef) (h : Resolves C U d) (ht : Resolves T U (fun i => Real.sqrt (d i)))
    (hh : H.IsHermitian) :
    Fisher.form d (coordinates U H) ≤ gamma C T H := by
  have he : (coordinates U H).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ hh
  have a : expect C (H*H) = Fisher.arithmetic d (coordinates U H) := by
    rw [expect,← trace_coordinates U,coordinates_mul,coordinates_mul,
      show coordinates U C = _ from h,diag_square d he,arithmetic_eq d he]
  have b : (trace (T*H*T*H)).re = Tradeoff.midpoint d (coordinates U H) := by
    rw [← trace_coordinates U,coordinates_mul,coordinates_mul,coordinates_mul,
      show coordinates U T = _ from ht]
    exact sqrt_square d he
  rw [gamma,skew,a,b]
  linarith only [Tradeoff.simpson (fun i => (strict_spectrum hc h i).le) (coordinates U H)]

theorem inverse_dual {C L H : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef)
    (hl : L.IsHermitian) (h : Resolves C U d) (hh : H.IsHermitian) :
    2*expect L H - gamma C (likelihood U (fun i => Real.sqrt (d i))) H ≤
    quadratic C L := by
  have hd := strict_spectrum hc h
  have hs : Fisher.Supported d (coordinates U L) := by
    intro i j e
    exact False.elim (e.elim (hd i).ne' (hd j).ne')
  rw [quadratic_eq hc hp hm hl h,← paired_coordinates U hl]
  linarith only [Fisher.dual (fun i => (hd i).le) hs (coordinates U H),
    simpson_matrix hc h (likelihood_resolves U _) hh]

end CQC.Testing
