import CQC.BoxFlip
import CQC.CoverRecord

/-! Sorting the two measurements and independently orienting their
binary labels preserves both the target deficit and the reserve. -/
noncomputable section
namespace CQC.Cover.Physical.Ordering
open CQC.Cover.Boundary CQC.Cover.Application
open scoped Matrix ComplexOrder

def oriented (Q : Setting) (M : Mat AB) :=
  if mean (bornTable Q M) < 0 then relabel Q perm else Q

theorem orient_pair {Q R : Setting} (hp : paired Q R) (M : Mat AB) :
    paired (oriented Q M) (oriented R M) := by
  unfold oriented
  split <;> split
  · exact paired_relabel hp perm perm
  · exact paired_relabel hp perm (Equiv.refl A)
  · exact paired_relabel hp (Equiv.refl A) perm
  exact hp

theorem orient_mean (Q : Setting) (M : Mat AB) :
    mean (bornTable (oriented Q M) M) = |mean (bornTable Q M)| := by
  unfold oriented
  split
  next h => rw [mean_flip,abs_of_neg h]
  next h => rw [abs_of_nonneg (le_of_not_gt h)]

theorem orient_variance (Q : Setting) (M : Mat AB) :
    variance (bornTable (oriented Q M) M) = variance (bornTable Q M) := by
  unfold oriented
  split
  · exact var_flip Q M
  rfl

theorem orient_info (Q : Setting) (M : Mat AB) :
    Entropy.mutualBits (bornTable (oriented Q M) M) = Entropy.mutualBits (bornTable Q M) := by
  unfold oriented
  split
  · exact info_relabel Q perm M
  rfl

def Ordered (k x z : ℝ) : Prop :=
  ∀ Q R : Setting, ∀ M : Mat AB, paired Q R → Interior M →
    mean (bornTable Q M) = x → mean (bornTable R M) = z →
    k*reserve Q R M ≤ Real.log 2 * defect Q R M

theorem Ordered.unsigned {k x z : ℝ} (h : Ordered k x z) {Q R : Setting} {M : Mat AB}
    (hp : paired Q R) (hi : Interior M)
    (hx : |mean (bornTable Q M)| = x) (hz : |mean (bornTable R M)| = z) :
    k*reserve Q R M ≤ Real.log 2 * defect Q R M := by
  have e := h _ _ _ (orient_pair hp M) hi ((orient_mean Q M).trans hx) ((orient_mean R M).trans hz)
  simpa only [defect,reserve,orient_mean,orient_variance,sq_abs,orient_info] using e

theorem Ordered.regional {k x z : ℝ} (h : Ordered k x z) : Regional k x z := by
  intro Q R M hp hi hx hz
  unfold smallMean at hx
  unfold largeMean at hz
  rcases le_total |mean (bornTable Q M)| |mean (bornTable R M)| with hq|hr
  · rw [min_eq_left hq] at hx
    rw [max_eq_right hq] at hz
    exact h.unsigned hp hi hx hz
  rw [min_eq_right hr] at hx
  rw [max_eq_left hr] at hz
  have e := h.unsigned (Q := R) (R := Q)
    ⟨unbiased_reverse hp.1,unbiased_reverse hp.2⟩ hi hx hz
  rw [show defect R Q M = defect Q R M by rw [defect,defect,
      add_comm (Entropy.mutualBits (bornTable R M))],
    show reserve R Q M = reserve Q R M by rw [reserve,reserve,add_comm]] at e
  exact e

end CQC.Cover.Physical.Ordering
