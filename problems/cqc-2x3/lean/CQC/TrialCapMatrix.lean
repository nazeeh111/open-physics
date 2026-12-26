import CQC.TrialChosen
import Mathlib.Tactic.Module

/-! Matrix evaluation of the one-direction trial. -/
noncomputable section
namespace CQC.Testing.Trial
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder

theorem cap_chosen (U V : Mat B) (c x z p j : ℝ) :
    chosen U V 0 (p • U) (j • V) 0 c 1 x z =
    (1+c*x*d z*j) • V + (-p-c*x*z*d z) • U + (c*j/6) • (U*V+V*U) := by
  simp only [chosen,oddCost,offset,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_zero,
    Matrix.zero_mul,smul_zero,zero_add,add_zero,sub_zero]
  module

theorem cap_even (C V : Mat B) (j : ℝ) :
    expect C (evenCost (j • V) 0) = j^2/3*expect C (V*V) := by
  simp only [evenCost,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_zero,smul_zero,
    add_zero,exp_scale]
  ring

theorem cap_odd (C U V : Mat B) (j : ℝ) :
    expect C (oddCost U (j • V) 0) = j/3*expect C (U*V+V*U) := by
  simp only [oddCost,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_zero,Matrix.zero_mul,
    smul_zero,zero_add,add_zero,exp_add,exp_scale]
  ring

end CQC.Testing.Trial
