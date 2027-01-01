import CQC.RadialCore
import CQC.LightPurity
import CQC.SectorCore
import CQC.ClosedSmallProved
import CQC.RigidResult

/-!
Given an actual list of row proofs, all states in the corresponding
closed rectangles or the analytic square satisfy the estimates. The
disk test transfers the result to a statement about A alone. The
product argument on the small square is due to the ReachEstimate
contribution. We use square_from_rate directly so this proof does
not import the independent seven-row examples.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial
open CQC.Cover.Physical CQC.Cover.Rigidity CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def region (s : List Address) (x z : ℝ) := z ≤ 1/5 ∨ hit s x z

variable {s : List Address} {r : ℕ} {Q R : Setting} {M : Mat AB}

theorem classification (checked : ∀ i ∈ s, row i = true)
    (hp : paired Q R) (hs : State M)
    (h : region s (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  rcases h with hz | ⟨i,hi,hc⟩
  · refine ⟨?_, Application.small_information hp hs hz, Application.small_equality hp hs hz⟩
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/400000000 ≤ 1/4000)
      (reserve_nonnegative Q R hs)).trans (Application.small_quantitative hp hs hz)
  exact ⟨Entry.quantitative_closed Application.verified_atoms (verified i (checked i hi)) hp hs hc,
    Entry.classified Application.verified_atoms (verified i (checked i hi)) hp hs hc⟩

theorem product (checked : ∀ i ∈ s, row i = true)
    (hp : paired Q R) (hs : State M)
    (h : region s (smallMean Q R M) (largeMean Q R M)) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rcases le_total (largeMean Q R M) (1/5) with hz|hz
  · exact Columns.square_from_rate hp hs hz (Application.small_quantitative hp hs hz)
  rw [show (1:ℝ)/10000000000 = 1/400000000 * (1/25) by norm_num]
  exact product_at hs (by norm_num) (classification checked hp hs h).1
    (outer_weight (Bloch.mean_bound hp.1 hs) hz)

theorem purity (pass : test s r = true) (bound : r < 8510000000000000)
    (hp : paired Q R) (hs : State M)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + (r : ℝ)/20000000000000000) :
    region s (smallMean Q R M) (largeMean Q R M) := by
  rcases le_or_gt (largeMean Q R M) (1/5) with hz|hz
  · exact .inl hz
  have h := mean_order Q R M
  apply Or.inr
  apply locate_disk pass bound h.1 h.2 hz
  linarith only [Bloch.mean_purity hp.1 hs,hq]

end CQC.Cover.Boxes.Recorded.Concrete.Radial

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem radial_product {s : List Concrete.Address} {r : ℕ}
    (checked : ∀ i ∈ s, Concrete.row i = true)
    (pass : Concrete.Radial.test s r = true) (bound : r < 8510000000000000)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + (r : ℝ)/20000000000000000) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm := by
  have hp := paired_frames ha hb
  exact measured_product hm (Concrete.Radial.product checked hp ⟨hm,ht⟩
    (Concrete.Radial.purity pass bound hp ⟨hm,ht⟩ hq))

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.classification
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.product
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.purity
#print axioms CQC.Cover.Support.radial_product
