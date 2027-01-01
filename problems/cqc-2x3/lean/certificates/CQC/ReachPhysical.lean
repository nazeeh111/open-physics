import CQC.ReachLocation
import CQC.LightPurity
import CQC.ClosedAxis
import CQC.StripWeights
import CQC.ExplicitBits
import CQC.UniformInformation
import CQC.RectProved
import CQC.ClosedSmallProved

/-! Consequences of the list of simultaneous matrix and disk tests.
The analytic square removes the lower cutoff in the geometric proof.
Only the purity of the qubit reduction occurs in the last test. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Reach
open Matrix CQC.Cover.Physical CQC.Cover.Rigidity CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable {Q R : Setting} {M : Mat AB}

def included (x z : ℝ) := domain x z ∨ located x z

theorem classification (checked : ∀ i ∈ ids, row i = true)
    (hp : paired Q R) (hs : State M)
    (h : included (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  rcases le_total (largeMean Q R M) (1/5) with hz|hz
  · refine ⟨?_, Application.small_information hp hs hz, Application.small_equality hp hs hz⟩
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/400000000 ≤ 1/4000)
      (reserve_nonnegative Q R hs)).trans (Application.small_quantitative hp hs hz)
  have hit : located (smallMean Q R M) (largeMean Q R M) :=
    h.elim (locate (mean_order Q R M).1 (mean_order Q R M).2 hz) id
  obtain ⟨i,hi,hc⟩ := hit
  exact ⟨Entry.quantitative_closed Application.verified_atoms (verified i (checked i hi)) hp hs hc,
    Entry.classified Application.verified_atoms (verified i (checked i hi)) hp hs hc⟩

theorem loss (checked : ∀ i ∈ ids, row i = true)
    (hp : paired Q R) (hs : State M)
    (h : included (smallMean Q R M) (largeMean Q R M)) :
    let r := 1/400000000 * smallMean Q R M ^ 2 * (1 - largeMean Q R M ^ 2)
    r / (1+r) * quantum M ≤ defect Q R M := by
  have hz : largeMean Q R M ≤ 1 := by
    nlinarith only [Bloch.mean_bound hp.1 hs, sq_nonneg (smallMean Q R M)]
  exact Relative.uniform hs (by norm_num) (mean_order Q R M).1 hz
    le_rfl le_rfl (classification checked hp hs h).1

theorem outer (checked : ∀ i ∈ ids, row i = true)
    (hp : paired Q R) (hs : State M)
    (h : included (smallMean Q R M) (largeMean Q R M)) (hz : 1/5 ≤ largeMean Q R M) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1:ℝ)/10000000000 = 1/400000000 * (1/25) by norm_num]
  exact product_at hs (by norm_num) (classification checked hp hs h).1
    (outer_weight (Bloch.mean_bound hp.1 hs) hz)

theorem quarter_weight {x z : ℝ} (hd : x^2+z^2 ≤ 1) (hz : 1/4 ≤ z) :
    1/16 ≤ crossWeight x z := by
  rcases le_total (z^2) (1/2) with h|h
  · unfold crossWeight
    have ez : (1/4:ℝ)^2 ≤ z^2 := pow_le_pow_left₀ (by norm_num) hz 2
    linarith only [ez,mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*z^2 by linarith only [h])]
  exact le_trans (by norm_num : (1:ℝ)/16 ≤ 1/2 * (1 - (1/2)/2))
    (radial_weight hd (by linarith only [h,sq_nonneg x]))

theorem higher (checked : ∀ i ∈ ids, row i = true)
    (hp : paired Q R) (hs : State M)
    (h : included (smallMean Q R M) (largeMean Q R M)) (hz : 1/4 ≤ largeMean Q R M) :
    1/6400000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rw [show (1:ℝ)/6400000000 = 1/400000000 * (1/16) by norm_num]
  exact product_at hs (by norm_num) (classification checked hp hs h).1
    (quarter_weight (Bloch.mean_bound hp.1 hs) hz)

theorem purity (checked : ∀ i ∈ ids, row i = true)
    (hp : paired Q R) (hs : State M)
    (hq : (trace (redA M * redA M)).re ≤ 1/2 + (22641509/100000000:ℝ)^2) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  (classification checked hp hs (Or.inl (Or.inl (Bloch.purity_limits hp.1 hs hq)))).2

end CQC.Cover.Boxes.Recorded.Concrete.Reach

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem from_purity (checked : ∀ i ∈ Concrete.Reach.ids, Concrete.row i = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + (22641509/100000000:ℝ)^2) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm := by
  rw [measured_eq (born_nonnegative _ hm),measured_eq (born_nonnegative _ hm),
      spectral_eq,spectral_eq,spectral_eq]
  exact (Concrete.Reach.purity checked (paired_frames ha hb) ⟨hm,ht⟩ hq).1

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.classification
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.loss
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.outer
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.quarter_weight
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.higher
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.purity
#print axioms CQC.Cover.Support.from_purity
