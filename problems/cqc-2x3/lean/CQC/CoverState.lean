import CQC.CoverSpectrum
import Mathlib.Data.Matrix.Kronecker

/-! Tensor-product projective measurements and the passage from full rank
to arbitrary density matrices. The argument here uses the maximally mixed
state. It transfers the global sign, without any lower bound on a
nonzero probability. Keeping fixed qubit means for sharper quantitative
bounds is a separate step of the paper. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Filter Topology
open scoped Matrix ComplexOrder Kronecker

abbrev A := Fin 2
abbrev B := Fin 3
abbrev AB := A × B

def redA (M : Mat AB) : Mat A :=
  ∑ j : B, M.submatrix (fun i => (i,j)) (fun i => (i,j))

def redB (M : Mat AB) : Mat B :=
  ∑ i : A, M.submatrix (fun j => (i,j)) (fun j => (i,j))

theorem redA_psd {M : Mat AB} (h : M.PosSemidef) : (redA M).PosSemidef := by
  rw [redA, Fin.sum_univ_three]
  exact ((h.submatrix _).add (h.submatrix _)).add (h.submatrix _)

theorem redB_psd {M : Mat AB} (h : M.PosSemidef) : (redB M).PosSemidef := by
  rw [redB, Fin.sum_univ_two]
  exact (h.submatrix _).add (h.submatrix _)

theorem redA_trace (M : Mat AB) : trace (redA M) = trace M := by
  rw [redA, Matrix.trace_sum]
  simp only [trace, diag_apply, submatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem redB_trace (M : Mat AB) : trace (redB M) = trace M := by
  rw [redB, Matrix.trace_sum]
  simp only [trace, diag_apply, submatrix_apply, Fintype.sum_prod_type]

theorem redA_mix (M : Mat AB) (t : ℝ) : redA (mix M (1/6) t) = mix (redA M) (1/2) t := by
  ext i k : 1
  simp only [redA, Fin.sum_univ_three, mix, add_apply, smul_apply, submatrix_apply,
    Matrix.one_apply, Prod.mk.injEq, and_true, Complex.real_smul]
  split <;> push_cast <;> ring

theorem redB_mix (M : Mat AB) (t : ℝ) : redB (mix M (1/6) t) = mix (redB M) (1/3) t := by
  ext i k : 1
  simp only [redB, Fin.sum_univ_two, mix, add_apply, smul_apply, submatrix_apply,
    Matrix.one_apply, Prod.mk.injEq, true_and, Complex.real_smul]
  split <;> push_cast <;> ring

structure Setting where
  first : Frame A
  second : Frame B

def unbiased {ι : Type*} [DecidableEq ι] [Fintype ι] (U V : Frame ι) : Prop :=
  ∀ i j, Complex.normSq ((star (U : Mat ι) * (V : Mat ι)) i j) = 1 / (Fintype.card ι : ℝ)

def paired (Q R : Setting) : Prop :=
  unbiased Q.first R.first ∧ unbiased Q.second R.second

def tensor (Q : Setting) : Mat AB :=
  (Q.first : Mat A) ⊗ₖ (Q.second : Mat B)

theorem tensor_star (Q : Setting) : star (tensor Q) =
    star (Q.first : Mat A) ⊗ₖ star (Q.second : Mat B) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [tensor, star_eq_conjTranspose, conjTranspose_apply, kronecker_apply, StarMul.star_mul]
  exact mul_comm _ _

theorem tensor_left (Q : Setting) : star (tensor Q) * tensor Q = 1 := by
  rw [tensor_star, tensor, ← mul_kronecker_mul, isometry, isometry, one_kronecker_one]

theorem tensor_right (Q : Setting) : tensor Q * star (tensor Q) = 1 := by
  rw [tensor_star, tensor, ← mul_kronecker_mul, onto, onto, one_kronecker_one]

def bornTable (Q : Setting) (M : Mat AB) : Boundary.Table :=
  fun i j => ((star (tensor Q) * M * tensor Q) (i,j) (i,j)).re

theorem born_nonnegative (Q : Setting) {M : Mat AB} (h : M.PosSemidef) (i : A) (j : B) :
    0 ≤ bornTable Q M i j := by
  have e := (h.conjTranspose_mul_mul_same (tensor Q)).2 (Pi.single (i,j) 1)
  simp only [mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct,
    one_mul, transpose_apply] at e
  exact (Complex.le_def.mp e).1

theorem born_total (Q : Setting) (M : Mat AB) :
    ∑ i, ∑ j, bornTable Q M i j = (trace M).re := by
  have h : trace (star (tensor Q) * M * tensor Q) = trace M := by
    rw [trace_mul_cycle, tensor_right, one_mul]
  rw [← h]
  simp only [bornTable, Matrix.trace, diag_apply, Fintype.sum_prod_type, Complex.re_sum]

theorem born_mix (Q : Setting) (M : Mat AB) (t : ℝ) (i : A) (j : B) :
    bornTable Q (mix M (1/6) t) i j = (1-t)*bornTable Q M i j + t/6 := by
  unfold bornTable mix
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, tensor_left]
  simp only [add_apply, smul_apply, one_apply_eq, Complex.add_re, Complex.smul_re,
    Complex.one_re, smul_eq_mul]
  ring

theorem measured_curve (Q : Setting) (M : Mat AB) :
    Continuous (fun t : ℝ => mutualBits (bornTable Q (mix M (1/6) t))) := by
  have h : Continuous (fun t : ℝ => bornTable Q (mix M (1/6) t)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp_rw [born_mix]
    fun_prop
  exact Boundary.information_continuous.comp h

def quantum (M : Mat AB) : ℝ := vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M

def defect (Q R : Setting) (M : Mat AB) : ℝ :=
  quantum M - (mutualBits (bornTable Q M) + mutualBits (bornTable R M))

def State (M : Mat AB) : Prop := M.PosSemidef ∧ trace M = 1

def Interior (M : Mat AB) : Prop :=
  M.PosDef ∧ trace M = 1 ∧ (redA M).PosDef ∧ (redB M).PosDef

theorem mix_state {M : Mat AB} (h : State M) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    Interior (mix M (1/6) t) := by
  refine ⟨mix_definite h.1 (by norm_num) ht h1, ?_, ?_, ?_⟩
  · rw [mix, trace_add, trace_smul, trace_smul, trace_one, h.2, Complex.real_smul,
      Complex.real_smul]
    norm_num [AB, A, B]
    ring
  · rw [redA_mix]
    exact mix_definite (redA_psd h.1) (by norm_num) ht h1
  · rw [redB_mix]
    exact mix_definite (redB_psd h.1) (by norm_num) ht h1

theorem defect_curve (Q R : Setting) {M : Mat AB} (h : M.PosSemidef) :
    Continuous (fun t : ℝ => defect Q R (mix M (1/6) t)) := by
  have e : Continuous (fun t : ℝ => quantum (mix M (1/6) t)) := by
    simp only [quantum, redA_mix, redB_mix]
    exact ((entropy_curve (redA_psd h).1 _).add
      (entropy_curve (redB_psd h).1 _)).sub (entropy_curve h.1 _)
  exact e.sub ((measured_curve Q M).add (measured_curve R M))

theorem arbitrary_rank (Q R : Setting)
    (bound : ∀ N : Mat AB, Interior N → 0 ≤ defect Q R N)
    {M : Mat AB} (h : State M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  have hlim : Tendsto (fun t : ℝ => defect Q R (mix M (1/6) t)) (𝓝[>] 0) (𝓝 (defect Q R M)) := by
    simpa only [mix_zero] using
      (defect_curve Q R h.1).continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := (0:ℝ)) |>.tendsto
  have e : (fun _ : ℝ => (0:ℝ)) ≤ᶠ[𝓝[>] 0] (fun t => defect Q R (mix M (1/6) t)) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
    exact bound _ (mix_state h ht.1 ht.2.le)
  exact sub_nonneg.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlim e)

end CQC.Cover.Physical
