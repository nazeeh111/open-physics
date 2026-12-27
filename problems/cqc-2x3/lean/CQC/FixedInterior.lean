import CQC.CoverMotion
import CQC.AxisFactor

/-! A positive definite product state with the two specified
signed qubit means. The sole restriction on the means is the
open disk inequality. The qutrit factor is maximally mixed. -/
noncomputable section
namespace CQC.Cover.Physical.Limits
open Matrix CQC.Cover.Boundary
open scoped Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem definite_shift {X : Mat ι} {r : ℝ} (hh : X.IsHermitian)
    (hs : X*X = r • (1 : Mat ι)) (hr : r < 1) : (1 + X).PosDef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1+X)
  rw [conjTranspose_add,conjTranspose_one,hh.eq] at h
  have he : mix ((1+X)*(1+X)) (1-r) (1/2) = 1+X := by
    rw [mix,Matrix.add_mul,one_mul,Matrix.mul_add,Matrix.mul_one,hs]
    module
  rw [← he]
  exact mix_definite h (sub_pos.mpr hr) (by norm_num) (by norm_num)

omit [DecidableEq ι] in
theorem definite_scale {X : Mat ι} {r : ℝ} (h : X.PosDef) (hr : 0 < r) : (r • X).PosDef := by
  refine ⟨?_,fun v hv => ?_⟩
  · rw [IsHermitian,conjTranspose_smul,star_trivial,h.1.eq]
  rw [smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
  have he : 0 < (r : ℂ) := by simpa [Complex.lt_def] using hr
  exact mul_pos he (h.2 _ hv)

def plane (U V : Frame A) (a b : ℝ) := a • axis U + b • axis V

theorem plane_hermitian (U V : Frame A) (a b : ℝ) : (plane U V a b).IsHermitian := by
  simp only [IsHermitian,plane,conjTranspose_add,conjTranspose_smul,star_trivial,
    (axis_hermitian U).eq,(axis_hermitian V).eq]

theorem plane_trace (U V : Frame A) (a b : ℝ) : trace (plane U V a b) = 0 := by
  rw [plane,trace_add,trace_smul,trace_smul,axis_trace,axis_trace,smul_zero,smul_zero,zero_add]

theorem plane_square {U V : Frame A} (hp : unbiased U V) (a b : ℝ) :
    plane U V a b * plane U V a b = (a^2+b^2) • (1 : Mat A) := by
  simp only [plane,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    axis_square,axes_anti hp]
  module

def seed (X : Mat A) : Mat AB := (1/6:ℝ) • ((1+X) ⊗ₖ (1 : Mat B))

theorem seed_left (X : Mat A) : redA (seed X) = (1/2:ℝ) • (1+X) := by
  ext i j : 1
  simp only [redA,seed,Fin.sum_univ_three,Matrix.add_apply,submatrix_apply,smul_apply,
    kronecker_apply,Matrix.one_apply_eq,mul_one,Complex.real_smul]
  push_cast
  ring

theorem seed_right (X : Mat A) (ht : trace X = 0) :
    redB (seed X) = (1/3:ℝ) • (1 : Mat B) := by
  have hs : ∀ (t : ℝ) (P : Mat AB), redB (t • P) = t • redB P := by
    intro t P
    ext i j : 1
    simp only [redB,Matrix.sum_apply,submatrix_apply,smul_apply,Finset.smul_sum]
  rw [seed,hs,recover_right,trace_add,ht,add_zero,
    show trace (1 : Mat A) = 2 by norm_num [A]]
  ext i j : 1
  simp only [smul_apply,smul_eq_mul,Complex.real_smul]
  push_cast
  ring

theorem seed_full {X : Mat A} {r : ℝ} (hh : X.IsHermitian) (ht : trace X = 0)
    (hs : X*X = r • (1 : Mat A)) (hr : r < 1) : Interior (seed X) := by
  have h : (X ⊗ₖ (1 : Mat B)).IsHermitian := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [conjTranspose_apply,kronecker_apply,StarMul.star_mul,hh.apply,
      Matrix.one_apply,apply_ite (star : ℂ → ℂ),star_one,star_zero]
    by_cases hj : j = l
    · subst l; simp
    simp [hj,Ne.symm hj]
  have hx : (X ⊗ₖ (1 : Mat B)) * (X ⊗ₖ (1 : Mat B)) = r • (1 : Mat AB) := by
    rw [← mul_kronecker_mul,Matrix.one_mul,hs,smul_kronecker,one_kronecker_one]
  refine ⟨?_,?_,?_,?_⟩
  · rw [seed,add_kronecker,one_kronecker_one]
    exact definite_scale (definite_shift h hx hr) (by norm_num)
  · rw [← redA_trace,seed_left,trace_smul,trace_add,ht,add_zero,Complex.real_smul]
    norm_num [A]
  · rw [seed_left]
    exact definite_scale (definite_shift hh hs hr) (by norm_num)
  rw [seed_right _ ht]
  exact definite_scale Matrix.PosDef.one (by norm_num)

theorem seed_means {Q R : Setting} (hp : paired Q R) (a b : ℝ) :
    let W := seed (plane Q.first R.first a b)
    mean (bornTable Q W) = a ∧ mean (bornTable R W) = b := by
  have e : trace (axis R.first * axis Q.first) = 0 := by rw [trace_mul_comm,axis_cross hp.1]
  have ht : trace (1 : Mat A) = 2 := by norm_num [A]
  simp only [born_mean,bias,seed_left,plane,Matrix.smul_mul,Matrix.add_mul,
    one_mul,axis_square,trace_smul,trace_add,axis_trace,axis_cross hp.1,e,ht,
    Complex.smul_re,Complex.add_re,Complex.zero_re,Complex.re_ofNat,smul_eq_mul]
  constructor <;> ring

end CQC.Cover.Physical.Limits
