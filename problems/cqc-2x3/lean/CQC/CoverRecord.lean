import CQC.CoverScores

/-! The record formula as a matrix identity in complex coordinates.
The qubit basis is arbitrary. The other readout needs only unbiasedness
on the qubit in order to erase the information in the record. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker

def record (U : Frame A) (T E : Mat B) : Mat AB :=
  (1/2 : ℝ) • ((1 : Mat A) ⊗ₖ T + axis U ⊗ₖ (T * E))

def basisPair (Q : Setting) : Frame AB :=
  ⟨tensor Q, tensor_left Q, tensor_right Q⟩

theorem record_transform (U : Frame A) (T E : Mat B) (Q : Setting) :
    star (tensor Q) * record U T E * tensor Q =
     (1/2 : ℝ) • ((1 : Mat A) ⊗ₖ (star (Q.second : Mat B) * T * (Q.second : Mat B)) +
       (star (Q.first : Mat A) * axis U * (Q.first : Mat A)) ⊗ₖ
         (star (Q.second : Mat B) * (T * E) * (Q.second : Mat B))) := by
  rw [record, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    tensor_star, tensor, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, isometry]

theorem axis_in_frame (U : Frame A) :
    star (U : Mat A) * axis U * (U : Mat A) = signs := by
  rw [axis]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (U : Mat A)), isometry, one_mul, Matrix.mul_one]

theorem score_into_signs (i : A) : signs i i = (signAt i : ℂ) := by
  by_cases h : i = 0 <;> simp [signs,signAt,h]

theorem record_aligned (Q : Setting) {T E : Mat B} {e : B → ℝ}
    (he : Resolves E Q.second e) :
    star (tensor Q) * record Q.first T E * tensor Q =
      let S := star (Q.second : Mat B) * T * (Q.second : Mat B)
      (1/2 : ℝ) • ((1 : Mat A) ⊗ₖ S + signs ⊗ₖ (S * diagR e)) := by
  dsimp only
  rw [record_transform, axis_in_frame, Matrix.mul_assoc (star (Q.second : Mat B)) (T*E),
    Matrix.mul_assoc T E, resolves_right he]
  simp only [Matrix.mul_assoc]

theorem record_born (Q : Setting) {T E : Mat B} {e : B → ℝ}
    (he : Resolves E Q.second e) :
    bornTable Q (record Q.first T E) =
      recordTable (fun j => ((star (Q.second : Mat B) * T * (Q.second : Mat B)) j j).re) e := by
  funext i j
  rw [bornTable, record_aligned Q he]
  simp only [smul_apply, add_apply, kronecker_apply, one_apply_eq, one_mul, score_into_signs,
    diagR, mul_diagonal, Complex.smul_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, smul_eq_mul, recordTable, law]
  ring

theorem record_resolves (Q : Setting) {T E : Mat B} {t d : B → ℝ}
    (ht : Resolves T Q.second t) (hd : Resolves E Q.second d) :
    Resolves (record Q.first T E) (basisPair Q) (Function.uncurry (recordTable t d)) := by
  change star (tensor Q) * _ * tensor Q = _
  unfold Resolves at ht
  rw [record_aligned Q hd]
  dsimp only
  rw [ht]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases hi : i = k
  · subst k
    by_cases hj : j = l
    · subst l
      simp only [smul_apply, add_apply, kronecker_apply, one_apply_eq, one_mul,
        score_into_signs, diagR, mul_diagonal, diagonal_apply_eq, Complex.real_smul,
        Function.uncurry_apply_pair, recordTable, law]
      push_cast
      ring
    · simp [diagR, kronecker_apply, diagonal_apply, hj, mul_diagonal]
  · simp [diagR, kronecker_apply, diagonal_apply, hi, Matrix.one_apply, signs]

theorem redA_tensor (X : Mat A) (Y : Mat B) : redA (X ⊗ₖ Y) = trace Y • X := by
  ext i k : 1
  simp only [redA, Matrix.sum_apply, submatrix_apply, kronecker_apply, smul_apply, trace,
    diag_apply, smul_eq_mul, ← Finset.mul_sum, mul_comm]

theorem record_reduced (U : Frame A) (T E : Mat B) :
    redA (record U T E) =
      (1/2 : ℝ) • (trace T • (1 : Mat A) + trace (T*E) • axis U) := by
  rw [← redA_tensor, ← redA_tensor]
  ext i k : 1
  simp only [redA, record, Matrix.sum_apply, submatrix_apply, smul_apply, add_apply,
    ← smul_sum, sum_add_distrib]

theorem resolves_first {Q : Setting} {M : Mat AB} (hs : State M) {E : Mat B}
    (hm : M = record Q.first (redB M) E) :
    Resolves (redA M) Q.first (firstMarg (bornTable Q M)) := by
  let S := star (Q.first : Mat A) * redA M * (Q.first : Mat A)
  have e : S.IsHermitian :=
    ((redA_psd hs.1).conjTranspose_mul_mul_same (Q.first : Mat A)).isHermitian
  change S = _
  ext i k : 1
  by_cases h : i = k
  · subst k
    rw [diagR,diagonal_apply_eq,first_table]
    have z := congrArg Complex.im (e.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at z
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im]
      linarith
  · rw [diagR,diagonal_apply_ne _ h]
    unfold S
    conv_lhs => rw [hm, record_reduced]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, isometry, axis_in_frame]
    simp [signs, Matrix.one_apply, diagonal_apply,h]

theorem unbiased_reverse {ι : Type*} [DecidableEq ι] [Fintype ι] {U V : Frame ι}
    (h : unbiased U V) : unbiased V U := by
  intro i j
  have a := h j i
  rw [show star (V : Mat ι) * (U : Mat ι) = star (star (U : Mat ι) * (V : Mat ι))
      by rw [Matrix.star_mul,star_star]]
  rw [star_eq_conjTranspose, conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  exact a

theorem erased_record {Q R : Setting} {M : Mat AB} (hs : State M)
    (h : unbiased Q.first R.first) {E : Mat B} (hm : M = record Q.first (redB M) E) :
    mutualBits (bornTable R M) = 0 := by
  have tot : ∑ i, ∑ j, bornTable R M i j = 1 := by rw [born_total, hs.2, Complex.one_re]
  have u (i : A) (j : B) : bornTable R M i j = secondMarg (bornTable R M) j / 2 := by
    rw [second_table]
    conv_lhs => rw [hm, bornTable, record_transform]
    simp only [smul_apply, add_apply, kronecker_apply, one_apply_eq, one_mul,
      zero_diagonal (unbiased_reverse h), zero_mul, add_zero, Complex.smul_re, smul_eq_mul]
    ring
  have e : ∑ j, secondMarg (bornTable R M) j = 1 := by
    show ∑ j, ∑ i, bornTable R M i j = 1
    rw [sum_comm]
    exact tot
  have p (i : A) : firstMarg (bornTable R M) i = 1/2 := by
    rw [firstMarg]
    calc
      _ = ∑ j, secondMarg (bornTable R M) j / 2 := sum_congr rfl fun j _ => u i j
      _ = _ := by rw [← sum_div,e]
  apply (Gibbs.independent_table (born_nonnegative R hs.1) tot).2.mpr
  intro i j
  rw [p, u i j]
  ring

end CQC.Cover.Physical
