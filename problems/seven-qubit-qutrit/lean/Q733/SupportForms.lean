import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.Order
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra of the transposed swaps after restriction to the supporting
ranges. The contraction identities are the hypotheses on A and B. -/
namespace Q733.SupportForms
open Matrix
open scoped Matrix ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 800000
local notation "M" => Matrix ι ι ℂ

omit [DecidableEq ι] in
theorem scaled_projection (H : M) (r : ℝ) (hr : 0 < r)
    (hadj : Hᴴ = H) (h2 : H*H = (r:ℂ) • H) : H.PosSemidef := by
  let z : ℂ := (Real.sqrt r : ℂ)⁻¹
  have hz : star z * z * r = 1 := by
    have hu : (Real.sqrt r : ℂ)^2 = r := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
    have hp : (Real.sqrt r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
    simp only [z, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← hu]
    field_simp
    exact pow_two _
  refine Matrix.posSemidef_iff_eq_transpose_mul_self.mpr ⟨z • H, ?_⟩
  rw [Matrix.conjTranspose_smul, hadj, Matrix.smul_mul, Matrix.mul_smul, h2,
      smul_smul, smul_smul, hz, one_smul]

def form (d : ℂ) (A B : M) : M :=
  (d^2-1) • (1:M) - d • (A+B) + (A*B+B*A)

theorem vanish (A B : M) (d : ℂ)
    (ha : A*A = d • A) (hab : A*B*A = A) :
    A * form d A B = 0 := by
  rw [form, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc A A B,
      ← Matrix.mul_assoc A B A, hab, ha, Matrix.smul_mul, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.zero_apply]
  ring

theorem two_swap (A B : M) (d : ℝ) (hd : 1 < d)
    (ha : A*A = (d:ℂ) • A) (hb : B*B = (d:ℂ) • B)
    (hab : A*B*A = A) (hba : B*A*B = B) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (form d A B).PosSemidef := by
  have va := vanish A B d ha hab
  have vb := vanish B A d hb hba
  have h : form d B A = form d A B := by
    simp only [form, add_comm B A, add_comm (B*A) (A*B)]
  rw [h] at vb
  apply scaled_projection _ (d^2-1) (by nlinarith only [hd])
  · simp only [form, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      hA, hB, star_pow, star_sub, star_one, Complex.star_def, Complex.conj_ofReal,
      map_pow, map_sub, map_one, add_comm (B*A) (A*B)]
  · let T := form d A B
    change (((d:ℂ)^2-1) • (1:M) - (d:ℂ) • (A+B) + (A*B+B*A)) * T = _
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc A B T, Matrix.mul_assoc B A T]
    simp only [T, va, vb, zero_add, smul_zero, sub_zero, Matrix.mul_zero, add_zero,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]

theorem one_swap (A : M) (d : ℝ) (hd : 0 < d)
    (ha : A*A = (d:ℂ) • A) (hA : Aᴴ = A) :
    ((d:ℂ) • (1:M) - A).PosSemidef := by
  apply scaled_projection _ d hd
  · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hA]
  · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ha, sub_self, sub_zero]
end
end Q733.SupportForms
