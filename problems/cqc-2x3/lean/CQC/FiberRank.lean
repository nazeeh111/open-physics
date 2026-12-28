import CQC.CoverState
import Mathlib.Data.Matrix.Rank

/-! The support is constant inside a line segment of density matrices.
Use the kernel formula to allow arbitrary ranks at its endpoints. -/
noncomputable section
namespace CQC.Lift
open CQC.Cover CQC.Cover.Physical Matrix
open scoped Matrix ComplexOrder

def line (M N : Mat AB) (t : ℝ) : Mat AB := (1-t) • M + t • N

variable {M N : Mat AB} {t : ℝ}

theorem line_hermitian (hm : M.IsHermitian) (hn : N.IsHermitian) (u : ℝ) :
    (line M N u).IsHermitian := by
  unfold Matrix.IsHermitian line
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hm.eq, hn.eq]
  simp

theorem real_nn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ (a : ℂ) := by
  simpa only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
    Complex.ofReal_im, and_true] using ha

theorem line_state (hm : State M) (hn : State N) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    State (line M N t) := by
  refine ⟨⟨line_hermitian hm.1.1 hn.1.1 t, fun v => ?_⟩, ?_⟩
  · rw [line, add_mulVec, dotProduct_add, smul_mulVec_assoc, smul_mulVec_assoc,
      dotProduct_smul, dotProduct_smul, Complex.real_smul, Complex.real_smul]
    exact add_nonneg (mul_nonneg (real_nn (sub_nonneg.mpr ht.2)) (hm.1.2 v))
      (mul_nonneg (real_nn ht.1) (hn.1.2 v))
  · rw [line, trace_add, trace_smul, trace_smul, hm.2, hn.2,
      Complex.real_smul, Complex.real_smul]
    push_cast
    ring

theorem line_table (Q : Setting) (h : bornTable Q N = bornTable Q M) (u : ℝ) :
    bornTable Q (line M N u) = bornTable Q M := by
  funext i j
  have e := congrFun (congrFun h i) j
  unfold bornTable at e ⊢
  rw [line, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, add_apply, smul_apply, smul_apply,
    Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, e]
  ring

theorem line_zero (hm : M.PosSemidef) (hn : N.PosSemidef) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (v : AB → ℂ) :
    line M N t *ᵥ v = 0 ↔ M *ᵥ v = 0 ∧ N *ᵥ v = 0 := by
  constructor
  · intro hv
    have h : star v ⬝ᵥ (line M N t *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [line, add_mulVec, dotProduct_add, smul_mulVec_assoc, smul_mulVec_assoc,
      dotProduct_smul, dotProduct_smul, Complex.real_smul, Complex.real_smul] at h
    have u := sub_pos.mpr ht.2
    obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg (real_nn u.le) (hm.2 v)) (mul_nonneg (real_nn ht.1.le) (hn.2 v))).mp h
    have c : ((1-t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast u.ne'
    have d : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    exact ⟨(hm.dotProduct_mulVec_zero_iff v).mp ((mul_eq_zero.mp a).resolve_left c),
      (hn.dotProduct_mulVec_zero_iff v).mp ((mul_eq_zero.mp b).resolve_left d)⟩
  · rintro ⟨a,b⟩
    rw [line, add_mulVec, smul_mulVec_assoc, smul_mulVec_assoc, a, b]
    simp

theorem line_rank (hm : M.PosSemidef) (hn : N.PosSemidef) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (line M N t).rank = (M+N).rank := by
  have ker : LinearMap.ker (line M N t).mulVecLin = LinearMap.ker (M+N).mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, line_zero hm hn ht]
    rw [← (hm.add hn).dotProduct_mulVec_zero_iff, add_mulVec, dotProduct_add,
      add_eq_zero_iff_of_nonneg (hm.2 v) (hn.2 v),
      hm.dotProduct_mulVec_zero_iff, hn.dotProduct_mulVec_zero_iff]
  have a := LinearMap.finrank_range_add_finrank_ker (line M N t).mulVecLin
  have b := LinearMap.finrank_range_add_finrank_ker (M+N).mulVecLin
  rw [ker] at a
  exact Nat.add_right_cancel (a.trans b.symm)

end CQC.Lift
#print axioms CQC.Lift.line_hermitian
#print axioms CQC.Lift.real_nn
#print axioms CQC.Lift.line_state
#print axioms CQC.Lift.line_table
#print axioms CQC.Lift.line_zero
#print axioms CQC.Lift.line_rank
