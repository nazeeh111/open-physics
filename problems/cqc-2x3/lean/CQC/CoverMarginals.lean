import CQC.CoverBasis

/-! The margins of the Born table and the matrices on the two factors.
The identities hold before the choice of any eigenbasis. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker

theorem second_trace (M : Mat AB) (Y : Mat B) :
    trace (M * ((1 : Mat A) ⊗ₖ Y)) = trace (redB M * Y) := by
  rw [redB, Finset.sum_mul, trace_sum]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, one_apply, submatrix_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def selector (i : ι) : Mat ι := diagonal (fun j => if j = i then 1 else 0)

theorem select_trace (N : Mat ι) (i : ι) : trace (N * selector i) = N i i := by
  simp [selector, trace, Matrix.mul_diagonal]

omit [DecidableEq ι] in
theorem trace_move (M T D : Mat ι) :
    trace (star T * M * T * D) = trace (M * (T * D * star T)) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm (star T)]
  simp only [Matrix.mul_assoc]

theorem first_table (Q : Setting) (M : Mat AB) (i : A) :
    firstMarg (bornTable Q M) i =
      ((star (Q.first : Mat A) * redA M * (Q.first : Mat A)) i i).re := by
  have h : redA (star (tensor Q) * M * tensor Q) i i =
      (star (Q.first : Mat A) * redA M * (Q.first : Mat A)) i i := by
    rw [← select_trace (redA (star (tensor Q) * M * tensor Q)) i, ← select_trace (star (Q.first : Mat A) * _ * _) i,
      ← local_trace, trace_move, trace_move (redA M), tensor_star, tensor,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, onto, local_trace]
  rw [← h]
  simp only [firstMarg, bornTable, redA, Matrix.sum_apply, submatrix_apply, Complex.re_sum]

theorem second_table (Q : Setting) (M : Mat AB) (j : B) :
    secondMarg (bornTable Q M) j =
      ((star (Q.second : Mat B) * redB M * (Q.second : Mat B)) j j).re := by
  have h : redB (star (tensor Q) * M * tensor Q) j j =
      (star (Q.second : Mat B) * redB M * (Q.second : Mat B)) j j := by
    rw [← select_trace (redB (star (tensor Q) * M * tensor Q)) j, ← select_trace (star (Q.second : Mat B) * _ * _) j,
      ← second_trace, trace_move, trace_move (redB M), tensor_star, tensor,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, onto, second_trace]
  rw [← h]
  simp only [secondMarg, bornTable, redB, Matrix.sum_apply, submatrix_apply, Complex.re_sum]

def productOfMarginals (M : Mat AB) := redA M ⊗ₖ redB M

theorem product_measurement (Q : Setting) (M : Mat AB) :
    star (tensor Q) * productOfMarginals M * tensor Q =
      (star (Q.first : Mat A) * redA M * (Q.first : Mat A)) ⊗ₖ
      (star (Q.second : Mat B) * redB M * (Q.second : Mat B)) := by
  rw [productOfMarginals, tensor_star, tensor, ← mul_kronecker_mul, ← mul_kronecker_mul]

theorem product_table {M : Mat AB} (hs : State M) (he : M = productOfMarginals M)
    (Q : Setting) (i : A) (j : B) :
    bornTable Q M i j = firstMarg (bornTable Q M) i * secondMarg (bornTable Q M) j := by
  have h := ((redA_psd hs.1).conjTranspose_mul_mul_same (Q.first : Mat A)).isHermitian.apply i i
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  have hz : ((star (Q.first : Mat A) * redA M * (Q.first : Mat A)) i i).im = 0 := by
    rw [star_eq_conjTranspose]
    linarith
  rw [first_table, second_table, bornTable]
  conv_lhs => rw [he, product_measurement, kronecker_apply, Complex.mul_re]
  rw [hz, zero_mul, sub_zero]

end CQC.Cover.Physical
