import CQC.CoverReconstruction
import CQC.CoverCoordinates

/-! Equality of the left and right likelihood actions forces both
commutation with the qutrit marginal and anticommutation on its support.
All the statements hold without an invertibility assumption. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

theorem reflect_other_axis {U V : Frame A} (hp : unbiased U V) :
    axis U * axis V * axis U = -axis V := by
  apply coordinates_injective U
  rw [coordinates_mul,coordinates_mul,
    show coordinates U (axis U) = signs from axis_in_frame U]
  have h : coordinates U (-axis V) = -coordinates U (axis V) := by
    simp only [coordinates,Matrix.mul_neg,Matrix.neg_mul]
  rw [h]
  ext i j : 1
  have hd (a : A) : coordinates U (axis V) a a = 0 := zero_diagonal hp a
  fin_cases i <;> fin_cases j <;>
    simp [signs,Matrix.diagonal_mul,Matrix.mul_diagonal,hd]

theorem recover_right (X : Mat A) (Y : Mat B) :
    redB (X ⊗ₖ Y) = trace X • Y := by
  ext i j : 1
  simp only [redB, Matrix.sum_apply, submatrix_apply, kronecker_apply, trace, diag_apply,
    smul_apply, smul_eq_mul, Finset.sum_mul]

theorem split_identity (U : Frame A) {D E F H : Mat B}
    (h : (1 : Mat A) ⊗ₖ D + axis U ⊗ₖ E = (1 : Mat A) ⊗ₖ F + (-axis U) ⊗ₖ H) :
    D = F ∧ E + H = 0 := by
  have hsum (X Y : Mat AB) : redB (X+Y) = redB X + redB Y := by
    ext i j : 1
    simp only [redB,Matrix.sum_apply,Matrix.add_apply,submatrix_apply,sum_add_distrib]
  have hr := congrArg redB h
  rw [hsum,hsum,recover_right,recover_right,recover_right,recover_right,
    axis_trace,trace_neg,axis_trace,neg_zero,zero_smul,zero_smul,add_zero,add_zero] at hr
  have ht : trace (1 : Mat A) ≠ 0 := by norm_num [trace_one,A]
  have hm : D = F := (smul_right_injective (Mat B) ht) hr
  refine ⟨hm,?_⟩
  have a := congrArg (fun N : Mat AB => (axis U ⊗ₖ (1 : Mat B)) * N) h
  dsimp only at a
  simp only [Matrix.mul_add, ← mul_kronecker_mul, Matrix.mul_neg, axis_square,
    Matrix.mul_one, one_mul] at a
  have b := congrArg redB a
  rw [hsum,hsum,recover_right,recover_right,recover_right,recover_right,
    axis_trace,trace_neg,zero_smul,zero_smul,zero_add,zero_add,neg_smul,← smul_neg] at b
  exact eq_neg_iff_add_eq_zero.mp ((smul_right_injective (Mat B) ht) b)

/-- The Z pinching is already a record. The X likelihood acts on that
pinching on both sides. These are precisely the two equality tests used
in the measured relative entropy proof. -/
theorem factor_commutation {U V : Frame A} {T C E : Mat B}
    (hp : unbiased U V)
    (h : record V T E * (1 + axis U ⊗ₖ C) = (1 + axis U ⊗ₖ C) * record V T E) :
    Commute T C ∧ T * (C * E + E * C) = 0 := by
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,one_mul] at h
  have ht := add_left_cancel h
  rw [record,Matrix.smul_mul,Matrix.mul_smul] at ht
  have h' := (smul_right_injective (Mat AB) (by norm_num : (1:ℝ)/2 ≠ 0)) ht
  have a := congrArg (fun N : Mat AB => N * (axis U ⊗ₖ (1 : Mat B))) h'
  dsimp only at a
  simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.mul_one, one_mul,
    reflect_other_axis hp, Matrix.mul_assoc (axis V) (axis U), axis_square] at a
  obtain ⟨hc,hanti⟩ := split_identity V a
  refine ⟨hc,?_⟩
  rw [Matrix.mul_add,← Matrix.mul_assoc, hc, Matrix.mul_assoc C, ← Matrix.mul_assoc T E,
    add_comm]
  exact hanti

theorem record_of_two_actions {Q R : Setting} {M : Mat AB} {C E : Mat B}
    {c e : B → ℝ} (hp : paired Q R) (hc : Resolves C Q.second c)
    (he : Resolves E R.second e) (bc : ∀ j, |c j| ≤ 1) (be : ∀ j, |e j| ≤ 1)
    (te : Commute (redB M) E)
    (hl : M = (1 + axis Q.first ⊗ₖ C) * record R.first (redB M) E)
    (hr : M = record R.first (redB M) E * (1 + axis Q.first ⊗ₖ C)) :
    HasRecord Q M ∨ HasRecord R M := by
  obtain ⟨tc,anti⟩ := factor_commutation hp.1 (hr.symm.trans hl)
  rcases qutrit_anticommutation hp.2 hc he tc te anti with h|h
  · right
    refine ⟨E,e,he,be,te,hr.trans ?_⟩
    have hx : redB M * E * C = 0 := by rw [te.eq, Matrix.mul_assoc,h,Matrix.mul_zero]
    rw [Matrix.mul_add, Matrix.mul_one, record, Matrix.smul_mul, Matrix.add_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul,hx,h,kronecker_zero,kronecker_zero,
      zero_add,smul_zero,add_zero]
  · left
    refine ⟨C,c,hc,bc,tc,hr.trans ?_⟩
    rw [record, h, kronecker_zero,add_zero,Matrix.smul_mul,Matrix.mul_add,
      Matrix.mul_one,← mul_kronecker_mul,one_mul,record]

end CQC.Cover.Physical
