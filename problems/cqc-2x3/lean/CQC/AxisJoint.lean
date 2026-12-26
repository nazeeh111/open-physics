import CQC.AxisRead
import CQC.AxisFactor

/-! Apply the equality case of projective relative entropy directly on
the six-dimensional system, with the record pinching as reference. -/
noncomputable section
namespace CQC.Cover.Physical.Fair
open Matrix Finset CQC.Entropy
open scoped Matrix ComplexOrder Kronecker

theorem joint_saturation {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hf : ∀ i, firstMarg (bornTable Q M) i = 1/2)
    {E : Mat B} {e : B → ℝ} (he : Resolves E R.second e)
    (be : ∀ j, |e j| ≤ 1) (te : Commute (redB M) E)
    (hn : Pinched M (record R.first (redB M) E))
    (hsat : vonNeumann (record R.first (redB M) E) - vonNeumann M ≤
      mutualBits (bornTable Q M)) :
    HasRecord Q M ∨ HasRecord R M := by
  let c := score (bornTable Q M)
  let C := likelihood Q.second c
  have hc : Resolves C Q.second c := likelihood_resolves _ _
  have bc : ∀ j, |c j| ≤ 1 := score_bound (born_nonnegative Q hs.1)
  have obs (i : AB) : 0 ≤ observed (basisPair Q) M i := observed_nonneg _ hs.1 _
  have eq := (pinched_information hs.1 hn (basisPair Q)).2
  have hgain : ∀ a, observed (basisPair Q) M a = gain c a *
      observed (basisPair Q) (record R.first (redB M) E) a := by
    rintro ⟨i,j⟩
    rw [pinched_law hp.1 hf,independent]
    change bornTable Q M i j = gain c (i,j) *
      (firstMarg (bornTable Q M) i * secondMarg (bornTable Q M) j)
    rw [hf]
    exact (score_law (born_nonnegative Q hs.1) i j).trans (by unfold gain c law; ring)
  have a := eq (by
    rw [pinched_law hp.1 hf, joint_relative obs]
    exact hsat) (gain c) hgain
  rw [gain_frame hc] at a
  exact record_of_two_actions hp hc he bc be te a.1 a.2

end CQC.Cover.Physical.Fair
