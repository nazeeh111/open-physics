import CQC.StripMaximum
import CQC.CoverMotion

/-! For any two mutually unbiased qubit frames, construct the projector
at a specified point of the unit circle in their plane. -/
noncomputable section
namespace CQC.Cover.Readout
open Matrix CQC.Entropy CQC.Cover.Physical
open scoped ComplexOrder
set_option maxHeartbeats 3000000

def direction (X Z : Frame Physical.A) (x r : ℝ) : Mat Physical.A :=
  x • axis X + r • axis Z

def point (X Z : Frame Physical.A) (x r : ℝ) : Mat Physical.A :=
  (1/2 : ℝ) • (1 + direction X Z x r)

variable {X Z : Frame Physical.A} {x r : ℝ}

theorem direction_square (hp : unbiased X Z) (hr : x^2+r^2=1) :
    direction X Z x r * direction X Z x r = 1 := by
  simp only [direction,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul,axis_square]
  rw [axes_anti hp,smul_neg,mul_comm r x,← sq,← sq]
  have e := congrArg (fun a : ℝ => a • (1 : Mat Physical.A)) hr
  simp only [add_smul,one_smul] at e
  refine Eq.trans ?_ e
  abel

theorem point_star (X Z : Frame Physical.A) (x r : ℝ) :
    star (point X Z x r) = point X Z x r := by
  have a : star (axis X) = axis X := (axis_hermitian X).eq
  have b : star (axis Z) = axis Z := (axis_hermitian Z).eq
  simp only [point,direction,star_add,star_smul,star_trivial,star_one,a,b]

theorem point_square (hp : unbiased X Z) (hr : x^2+r^2=1) :
    point X Z x r * point X Z x r = point X Z x r := by
  rw [point,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,direction_square hp hr]
  have e : (1 : Mat Physical.A) + direction X Z x r + (direction X Z x r + 1) =
      (2 : ℝ) • ((1 : Mat Physical.A) + direction X Z x r) := by
    rw [two_smul]
    abel
  rw [e,smul_smul,smul_smul,show (1/2:ℝ)*(1/2)*2=1/2 by norm_num]

theorem point_trace (X Z : Frame Physical.A) (x r : ℝ) :
    trace (point X Z x r) = 1 := by
  simp only [point,direction,trace_smul,trace_add,axis_trace,smul_zero,add_zero]
  norm_num [Physical.A,Complex.real_smul]

theorem point_first (hp : unbiased X Z) (x r : ℝ) :
    bias (point X Z x r) X = x := by
  have e : trace (axis Z * axis X) = 0 := by rw [trace_mul_comm,axis_cross hp]
  simp only [bias,point,direction,Matrix.smul_mul,Matrix.add_mul,
    Matrix.one_mul,axis_square,trace_smul,trace_add,axis_trace,e,smul_zero,
    add_zero,zero_add,Complex.smul_re,smul_eq_mul]
  norm_num [Physical.A]
  ring

theorem point_second (hp : unbiased X Z) (x r : ℝ) (i : Physical.A) :
    observed Z (point X Z x r) i = law r i := by
  have e := zero_diagonal (unbiased_reverse hp) i
  rw [observed,coordinates,point,direction]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_one,isometry,axis_in_frame,smul_apply,add_apply,one_apply_eq,
    e,smul_zero,zero_add,score_into_signs,Complex.smul_re,Complex.add_re,
    Complex.one_re,Complex.ofReal_re,smul_eq_mul,law]
  ring

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.direction_square
#print axioms CQC.Cover.Readout.point_star
#print axioms CQC.Cover.Readout.point_square
#print axioms CQC.Cover.Readout.point_trace
#print axioms CQC.Cover.Readout.point_first
#print axioms CQC.Cover.Readout.point_second
