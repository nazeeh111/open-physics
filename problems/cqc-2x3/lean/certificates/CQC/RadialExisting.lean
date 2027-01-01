import CQC.JoinedPurity
import CQC.RadialPhysical

/-!
Apply the product estimate to the first verified list. On the
boundary of the small square either route is valid. The region and
purity cut in the first paper are unchanged.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Reach
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable {Q R : Setting} {M : Mat AB}

theorem in_region (h : included (smallMean Q R M) (largeMean Q R M)) :
    Radial.region ids (smallMean Q R M) (largeMean Q R M) := by
  rcases le_total (largeMean Q R M) (1/5) with hz|hz
  · exact Or.inl hz
  exact Or.inr (h.elim (locate (mean_order Q R M).1 (mean_order Q R M).2 hz) id)

theorem checked_gap (hp : paired Q R) (hs : State M)
    (h : included (smallMean Q R M) (largeMean Q R M)) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M :=
  Radial.product confirmed hp hs (in_region h)

theorem checked_at_purity (hp : paired Q R) (hs : State M)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + (22641509/100000000:ℝ)^2) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M :=
  checked_gap hp hs (Or.inl (Or.inl (Bloch.purity_limits hp.1 hs hq)))

end CQC.Cover.Boxes.Recorded.Concrete.Reach

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem product_at_checked_purity
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + (22641509/100000000:ℝ)^2) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  measured_product hm (Concrete.Reach.checked_at_purity (paired_frames ha hb) ⟨hm,ht⟩ hq)

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.in_region
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.checked_gap
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.checked_at_purity
#print axioms CQC.Cover.Support.product_at_checked_purity
