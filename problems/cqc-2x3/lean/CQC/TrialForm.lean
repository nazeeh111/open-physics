import CQC.TrialPhysical

/-! Linear trace formulas and the cost of adding a complex scalar
to a self-adjoint observable. Both product orders agree. -/
noncomputable section
namespace CQC.Testing.Trial
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate

theorem exp_add (C H K : Mat B) :
    expect C (H+K) = expect C H + expect C K := by
  rw [expect,mul_add,trace_add,Complex.add_re]; rfl

theorem exp_sub (C H K : Mat B) :
    expect C (H-K) = expect C H - expect C K := by
  rw [expect,Matrix.mul_sub,trace_sub,Complex.sub_re]; rfl

theorem add_exp (C H K : Mat B) :
    expect (C+H) K = expect C K + expect H K := by
  rw [expect,add_mul,trace_add,Complex.add_re]; rfl

theorem sub_exp (C H K : Mat B) :
    expect (C-H) K = expect C K - expect H K := by
  rw [expect,Matrix.sub_mul,trace_sub,Complex.sub_re]; rfl

theorem exp_scale (C H : Mat B) (r : ℝ) :
    expect C (r • H) = r*expect C H := by
  rw [expect,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]; rfl

theorem scale_exp (C H : Mat B) (r : ℝ) :
    expect (r • C) H = r*expect C H := by
  rw [expect,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]; rfl

theorem exp_one (C : Mat B) : expect C 1 = (trace C).re := by rw [expect,Matrix.mul_one]

theorem exp_star_shift (W F : Mat B) (a : ℂ) :
    expect (star W) (F+a • 1) = expect (star W) F + a.re*(trace W).re + a.im*(trace W).im := by
  rw [exp_add]
  unfold expect
  rw [Matrix.mul_smul,Matrix.mul_one,
    trace_smul,smul_eq_mul,star_eq_conjTranspose,trace_conjTranspose,
    Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

def scalarProduct (F : Mat B) (a : ℂ) :=
  F*F + (2*a.re) • F + (a.re^2+a.im^2) • (1:Mat B)

theorem expand_product (F : Mat B) (a : ℂ) :
    (F+a • 1)*(F+conj a • 1) = scalarProduct F a := by
  have ha : conj a+a = ((2*a.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp
    ring
  have hb : a*conj a = ((a.re^2+a.im^2:ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_apply,sq,sq]
  have scalar (r : ℝ) (H : Mat B) : (r:ℂ) • H = r • H := by
    ext i j : 1
    simp [Complex.real_smul]
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,smul_smul,
    ← add_assoc,add_assoc (F*F),← add_smul,ha,hb,scalar,scalar,scalarProduct]

theorem products {F : Mat B} (hf : F.IsHermitian) (a : ℂ) :
    (F+a • 1)*star (F+a • 1) = scalarProduct F a ∧
    star (F+a • 1)*(F+a • 1) = scalarProduct F a := by
  rw [star_add,show star F = F from hf,star_smul,star_one,Complex.star_def]
  refine ⟨expand_product F a,?_⟩
  simpa [scalarProduct] using expand_product F (conj a)

end CQC.Testing.Trial
