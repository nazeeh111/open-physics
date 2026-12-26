import CQC.AxisRead
import CQC.CoverConditional

/-! Saturation of the qutrit readout identifies the complete qubit
pinching, including coherences inside repeated likelihood spaces. -/
noncomputable section
namespace CQC.Cover.Physical.Fair
open Matrix Finset CQC.Entropy
open scoped Matrix ComplexOrder Kronecker

theorem binary_multiplier (V : Frame B) (e : B → ℝ) (i : A) :
    likelihood V (fun j => law (e j) i) =
      (1/2 : ℝ) • (1 + signAt i • likelihood V e) := by
  apply coordinates_injective V
  have a : coordinates V ((1/2 : ℝ) • (1 + signAt i • likelihood V e)) =
      (1/2 : ℝ) • (1 + signAt i • coordinates V (likelihood V e)) := by
    rw [coordinates, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, isometry, Matrix.mul_smul, Matrix.smul_mul, coordinates]
  rw [a, likelihood, coordinates_inFrame, likelihood, coordinates_inFrame]
  ext j k : 1
  by_cases h : j = k
  · subst k
    simp only [diagR,diagonal_apply_eq,smul_apply,add_apply,one_apply_eq,
      Complex.real_smul,law]
    push_cast
    ring
  simp [diagR,diagonal_apply,Matrix.one_apply,h]

theorem pinched_record {U : Frame A} {M : Mat AB} (hs : State M) {E : Mat B}
    (row : ∀ i, condB U M i =
      (1/2 : ℝ) • (redB M + signAt i • (redB M * E))) :
    Pinched M (record U (redB M) E) ∧
    vonNeumann (record U (redB M) E) = ∑ i, vonNeumann (condB U M i) := by
  let D := basisPair ⟨U,1⟩
  have hr : coordinates D (record U (redB M) E) =
      (1/2 : ℝ) • ((1 : Mat A) ⊗ₖ redB M + signs ⊗ₖ (redB M * E)) := by
    change star (tensor ⟨U,1⟩) * record _ _ _ * tensor ⟨U,1⟩ = _
    rw [record_transform, axis_in_frame U]
    change (1/2:ℝ) • ((1 : Mat A) ⊗ₖ (star (1:Mat B) * _ * 1)
      + signs ⊗ₖ (star (1:Mat B) * _ * 1)) = _
    simp only [star_one, one_mul, Matrix.mul_one]
  refine pinch_blocks rowsAB D hs.1 ?_
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [hr]
  change _ = if i = k then coordinates D M (i,j) (k,l) else 0
  by_cases hi : i = k
  · subst k
    rw [if_pos rfl]
    change _ = condB U M i j l
    rw [row]
    simp only [smul_apply,add_apply,kronecker_apply,one_apply_eq,one_mul,
      score_into_signs,Complex.real_smul]
  rw [if_neg hi]
  simp [kronecker_apply, signs, diagonal_apply, Matrix.one_apply, hi]

theorem label_saturation {M : Mat AB} (hs : State M) (R : Setting)
    (h : vonNeumann (redB M) + bits (firstMarg (bornTable R M)) -
      ∑ i, vonNeumann (condB R.first M i) ≤ mutualBits (bornTable R M)) :
    ∃ (E : Mat B) (e : B → ℝ), Resolves E R.second e ∧ (∀ j, |e j| ≤ 1) ∧
      Commute (redB M) E ∧ Pinched M (record R.first (redB M) E) ∧
      vonNeumann (record R.first (redB M) E) = ∑ i, vonNeumann (condB R.first M i) := by
  let e := score (bornTable R M)
  let E := likelihood R.second e
  have sat := (ensemble_information (condB_psd R.first hs.1) (redB_psd hs.1)
    (condB_total R.first M) R.second (bornTable R M) (condB_table R M)).2 h
  have banks (i : A) : condB R.first M i =
        (1/2 : ℝ) • (redB M + signAt i • (E * redB M)) ∧
      condB R.first M i = (1/2 : ℝ) • (redB M + signAt i • (redB M * E)) := by
    have a := sat i (fun j => law (e j) i) (by
      intro j
      rw [show observed R.second (redB M) j = secondMarg (bornTable R M) j from
        (second_table R M j).symm]
      exact score_law (born_nonnegative R hs.1) i j)
    rw [binary_multiplier,Matrix.smul_mul,Matrix.add_mul,one_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at a
    exact a
  have com : Commute (redB M) E := by
    have hd := (banks 0).2.symm.trans (banks 0).1
    rw [show signAt 0 = 1 by simp [signAt],one_smul,one_smul] at hd
    exact add_left_cancel ((smul_right_injective (Mat B) (by norm_num : (1:ℝ)/2 ≠ 0)) hd)
  exact ⟨E,e,likelihood_resolves _ _,score_bound (born_nonnegative R hs.1),com,
    pinched_record hs (fun i => (banks i).2)⟩

end CQC.Cover.Physical.Fair
