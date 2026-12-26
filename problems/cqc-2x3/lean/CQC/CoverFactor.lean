import CQC.CoverDephasing

/-! At saturation with a diagonal marginal, the reference pinching is a record.
The joint state is recovered by multiplying this record on either side. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Cover.Boundary

def binaryLikelihood (Q : Setting) (M : Mat AB) (a : AB) :=
  1 + signAt a.1 * scoreAt (bornTable Q M) a.2

theorem lifted_score (R : Setting) (M : Mat AB) :
    likelihood (basisPair R) (binaryLikelihood R M) = 1 + axis R.first ⊗ₖ scoreOp R M := by
  apply coordinates_injective (basisPair R)
  rw [show coordinates (basisPair R) (likelihood _ _) = _ from likelihood_resolves _ _]
  have he : coordinates R.second (scoreOp R M) = _ := score_resolves R M
  have hadd (V : Frame AB) (X Y : Mat AB) :
      coordinates V (X+Y) = coordinates V X + coordinates V Y := by
    rw [coordinates,Matrix.mul_add,Matrix.add_mul]; rfl
  rw [hadd,coordinates_one,basis_transform,show coordinates R.first (axis R.first) =
    signs from axis_in_frame _,he]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases hi : i = k
  · subst k
    by_cases hj : j = l
    · subst l
      simp [diagR,binaryLikelihood,kronecker_apply,score_into_signs]
    · simp [diagR,diagonal_apply,one_apply,hj]
  · simp [diagR,signs,diagonal_apply,one_apply,hi]

theorem diagonal_saturation {Q R : Setting} {M : Mat AB}
    (hs : State M) (hp : unbiased R.first Q.first)
    (hf : mean (bornTable R M) = 0)
    (hd : Resolves (redA M) Q.first (observed Q.first (redA M)))
    (he : defect Q R M = 0) :
    Commute (redB M) (scoreOp Q M) ∧
    (M = (1 + axis R.first ⊗ₖ scoreOp R M) * record Q.first (redB M) (scoreOp Q M)) ∧
    (M = record Q.first (redB M) (scoreOp Q M) * (1 + axis R.first ⊗ₖ scoreOp R M)) := by
  have e : quantum M = mutualBits (bornTable Q M) + mutualBits (bornTable R M) :=
    sub_eq_zero.mp he
  have hq : qubitLabel Q.first M ≤ mutualBits (bornTable Q M) := by
    linarith only [e,diagonal_gain hs hp hf hd]
  obtain ⟨te,hrec⟩ := pinch_record hs.1 hq
  have hp' := pinch_exact Q.first hs.1
  have r := (pinched_information hs.1 hp'.1 (basisPair R)).2
  have hv : ∀ a, 0 ≤ observed (basisPair R) M a := observed_nonneg _ hs.1
  have ht : vonNeumann (qubitPinch Q.first M) - vonNeumann M ≤
      classicalD (observed (basisPair R) M) (observed (basisPair R) (qubitPinch Q.first M))
        / Real.log 2 := by
    rw [observed_factor hs hp hf,joint_relative hv,hp'.2]
    change _ ≤ mutualBits (bornTable R M)
    have h := (qubit_measurement Q hs.1).1
    rw [quantum,entropy_eq (redA_psd hs.1).isHermitian hd] at e
    unfold qubitLabel at h
    linarith only [e,h]
  have hw : ∀ i, observed (basisPair R) M i =
      binaryLikelihood R M i * observed (basisPair R) (qubitPinch Q.first M) i := by
    rintro ⟨i,j⟩
    rw [bias_one R hs.1]
    change _ = binaryLikelihood R M (i,j) * bornTable R (qubitPinch Q.first M) i j
    rw [pinch_flat hp]
    unfold binaryLikelihood law
    ring
  have b := r ht _ hw
  rw [lifted_score,hrec] at b
  exact ⟨te,b⟩

end CQC.Cover.Physical
