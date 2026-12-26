import CQC.CoverConditionalScores

/-! The qubit pinching, its entropy, and the reference distribution in the
complementary setting. The dephased qubit gives a fair bit independent of the qutrit readout. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Cover.Boundary

def qubitPinch (U : Frame A) (M : Mat AB) :=
  (1/2 : ℝ) • ((1 : Mat A) ⊗ₖ redB M + axis U ⊗ₖ (condB U M 0 - condB U M 1))

theorem basis_transform (Q : Setting) (S : Mat A) (T : Mat B) :
    coordinates (basisPair Q) (S ⊗ₖ T) =
      coordinates Q.first S ⊗ₖ coordinates Q.second T := by
  change star (tensor Q) * _ * tensor Q = _
  rw [tensor_star,tensor,← mul_kronecker_mul,← mul_kronecker_mul]
  rfl

theorem coordinates_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Frame ι) (M N : Mat ι) (a : ℝ) :
    coordinates U (a • (M+N)) = a • (coordinates U M + coordinates U N) := by
  simp only [coordinates,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]

theorem coordinates_one {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Frame ι) :
    coordinates U 1 = 1 := by rw [coordinates,Matrix.mul_one,isometry]

theorem coordinates_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Mat ι) :
    coordinates 1 M = M := by
  change star (1 : Mat ι) * M * 1 = _
  simp

theorem pinch_coordinates (U : Frame A) (M : Mat AB) (i j : AB) :
    coordinates (basisPair ⟨U,1⟩) (qubitPinch U M) i j =
      if i.1 = j.1 then coordinates (basisPair ⟨U,1⟩) M i j else 0 := by
  have hd : coordinates U (axis U) = signs := axis_in_frame U
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  rw [qubitPinch, coordinates_affine,basis_transform,basis_transform]
  simp only [coordinates_one,coordinates_identity,hd,smul_apply,add_apply,kronecker_apply]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, one_apply_eq, one_mul,score_into_signs,← condB_total U,
      Fin.sum_univ_two,Matrix.add_apply,Matrix.sub_apply]
    change _ = condB U M i a b
    fin_cases i <;> norm_num [signAt,Complex.real_smul] <;> ring
  · simp [hij,one_apply,signs,diagonal_apply]

theorem pinch_exact (U : Frame A) {M : Mat AB} (hm : M.PosSemidef) :
    Pinched M (qubitPinch U M) ∧
    vonNeumann (qubitPinch U M) = ∑ i, vonNeumann (condB U M i) :=
  pinch_blocks rowsAB (basisPair ⟨U,1⟩) hm (pinch_coordinates U M)

theorem pinch_flat {U : Frame A} {R : Setting} (hp : unbiased R.first U) (M : Mat AB)
    (i : A) (j : B) : bornTable R (qubitPinch U M) i j =
      secondMarg (bornTable R M) j / 2 := by
  have h : coordinates R.first (axis U) i i = 0 := zero_diagonal hp i
  change observed (basisPair R) (qubitPinch U M) (i,j) = _
  rw [observed,qubitPinch,coordinates_affine,basis_transform,basis_transform,coordinates_one,
    smul_apply,add_apply,kronecker_apply,kronecker_apply,h,zero_mul,add_zero,one_apply_eq,
    one_mul,Complex.smul_re,smul_eq_mul,col_law]
  unfold observed
  ring

theorem pinch_record {Q : Setting} {M : Mat AB} (hm : M.PosSemidef)
    (he : qubitLabel Q.first M ≤ mutualBits (bornTable Q M)) :
    Commute (redB M) (scoreOp Q M) ∧
      qubitPinch Q.first M = record Q.first (redB M) (scoreOp Q M) := by
  obtain ⟨h,b⟩ := tight_blocks hm he
  refine ⟨h,?_⟩
  have sub : condB Q.first M 0 - condB Q.first M 1 = redB M * scoreOp Q M := by
    rw [b,b]
    norm_num [signAt]
    ext i j : 1
    simp only [Matrix.sub_apply,Matrix.add_apply,smul_apply,neg_apply,Complex.real_smul]
    push_cast
    ring
  rw [qubitPinch,sub,record]

theorem observed_factor {Q R : Setting} {M : Mat AB}
    (hs : State M) (hp : unbiased R.first Q.first)
    (hf : mean (bornTable R M) = 0) :
    observed (basisPair R) (qubitPinch Q.first M) =
      independent (observed (basisPair R) M) := by
  funext a
  obtain ⟨i,j⟩ := a
  change bornTable R (qubitPinch Q.first M) i j =
    firstMarg (bornTable R M) i * secondMarg (bornTable R M) j
  rw [pinch_flat hp,row_law,uniform_law hs hf]
  ring

theorem bias_one (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) :
    ∀ i j, (observed (basisPair Q) M) (i,j) =
      law (scoreAt (bornTable Q M) j) i * secondMarg (bornTable Q M) j := by
  intro i j
  rw [col_law]
  exact score_law Q hm i j

theorem diagonal_gain {Q R : Setting} {M : Mat AB}
    (hs : State M) (hp : unbiased R.first Q.first)
    (hf : mean (bornTable R M) = 0)
    (hd : Resolves (redA M) Q.first (observed Q.first (redA M))) :
    qubitLabel Q.first M + mutualBits (bornTable R M) ≤ quantum M := by
  have h := (pinched_information hs.1 (pinch_exact Q.first hs.1).1 (basisPair R)).1
  have he : ∀ a, 0 ≤ observed (basisPair R) M a :=
    observed_nonneg (basisPair R) hs.1
  rw [observed_factor hs hp hf,joint_relative he,(pinch_exact Q.first hs.1).2] at h
  change mutualBits (bornTable R M) ≤ _ at h
  rw [quantum,qubitLabel,entropy_eq (redA_psd hs.1).isHermitian hd]
  linarith only [h]

end CQC.Cover.Physical
