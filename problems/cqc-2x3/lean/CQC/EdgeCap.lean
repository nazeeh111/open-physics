import CQC.EdgeRescale
import CQC.ThreeEstimates

/-! The physical cap region under the two fixed qutrit tests only. -/

noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

variable {Q R : Setting} {M : Mat AB}

theorem cap_variance (Q : Setting) (hs : State M) : 0 ≤ variance (bornTable Q M) :=
  variance_nonnegative (born_nonnegative Q hs.1) (by rw [born_total,hs.2,Complex.one_re])

theorem CapTests.ordered (H : CapTests) (hp : paired Q R) (hi : Interior M)
    (hx : 1999/2000 ≤ |mean (bornTable Q M)|) (hz : mean (bornTable R M) ≠ 0) :
    (1/500:ℝ)*reserve Q R M ≤ Real.log 2 * defect Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have p : Edge.Biased (mean (bornTable Q M)) (mean (bornTable R M)) := by
    apply Edge.Biased.mk hx
    rw [born_mean,born_mean]
    exact open_disk hi.2.2.1 ((redA_trace M).trans hi.2.1) hp.1
  have hb := redB_psd hs.1
  have rt := qroot_square hb
  have hmat := H.scaled rt p hz (cap_admissible hp hs p _)
  rw [score_variance Q hs,score_variance R hs] at hmat
  have hch := cheap (unbiased_reverse hp.1) hi
  rw [show defect R Q M = defect Q R M by rw [defect,defect,add_comm
    (CQC.Entropy.mutualBits (bornTable R M))],mul_assoc (2:ℝ) (Real.log 2)] at hch
  have hsk := skew_nonneg (centered_star Q M) (qroot_star hb)
  rw [rt] at hsk
  have e := p.pay (cap_variance R hs) (cap_variance Q hs) hsk
    (cap_trace_bound (unbiased_reverse hp.1) hs.1 p.tall.abs_bound)
    (cap_signal hp.1 hi p) hch hmat
  have d := mul_le_of_le_one_left (cap_variance R hs) p.near.high.lt.le
  unfold reserve
  linarith only [e,d]

/-- The cap field of the common all-rank reduction uses only the two
fixed endpoint comparisons once the signed trial has been proved. -/
theorem CapTests.region (H : CapTests) (x z : ℝ)
    (hx : 0 < x) (_ : x ≤ z) (_ : x^2+z^2 < 1) (hz : 1999/2000 ≤ z) :
    Application.Regional (1/500) x z := by
  intro Q R M hp hi h1 h2
  rw [← h1,smallMean,lt_min_iff] at hx
  rw [← h2,largeMean] at hz
  rcases le_total |mean (bornTable R M)| |mean (bornTable Q M)| with h|h
  · rw [max_eq_left h] at hz
    exact H.ordered hp hi hz (abs_pos.mp hx.2)
  rw [max_eq_right h] at hz
  have e := H.ordered (Q := R) (R := Q) ⟨unbiased_reverse hp.1,unbiased_reverse hp.2⟩
    hi hz (abs_pos.mp hx.1)
  rw [show defect R Q M = defect Q R M by rw [defect,defect,add_comm
    (CQC.Entropy.mutualBits (bornTable R M))],
    show reserve R Q M = reserve Q R M by rw [reserve,reserve,add_comm]] at e
  exact e

end CQC.Cover.Physical.Bloch
