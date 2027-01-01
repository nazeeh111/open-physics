import CQC.ReachPhysical
import CQC.RigidClose

/-! Use the small-square product bound at the origin. The coefficient
in the conclusion holds up to all edges of the covered region. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Reach
open Matrix CQC.Cover.Physical CQC.Cover.Rigidity CQC.Entropy
open scoped Matrix ComplexOrder

variable {Q R : Setting} {M : Mat AB}

theorem full_product (checked : ∀ i ∈ ids, row i = true)
    (hp : paired Q R) (hs : State M)
    (h : included (smallMean Q R M) (largeMean Q R M)) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M := by
  rcases le_total (largeMean Q R M) (1/5) with hz|hz
  · exact square_complete hp hs hz
  exact outer checked hp hs h hz

theorem purity_product (checked : ∀ i ∈ ids, row i = true)
    (hp : paired Q R) (hs : State M)
    (hq : (trace (redA M * redA M)).re ≤ 1/2 + (22641509/100000000:ℝ)^2) :
    1/10000000000 * (mutualBits (bornTable Q M) * mutualBits (bornTable R M)) ≤
      defect Q R M :=
  full_product checked hp hs (Or.inl (Or.inl (Bloch.purity_limits hp.1 hs hq)))

end CQC.Cover.Boxes.Recorded.Concrete.Reach

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem product_from_purity (checked : ∀ i ∈ Concrete.Reach.ids, Concrete.row i = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + (22641509/100000000:ℝ)^2) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/10000000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm := by
  have bound := Concrete.Reach.purity_product checked (paired_frames ha hb) ⟨hm,ht⟩ hq
  rw [measured_eq (born_nonnegative _ hm),measured_eq (born_nonnegative _ hm),
      spectral_eq,spectral_eq,spectral_eq]
  rw [defect,quantum] at bound
  linarith only [bound]

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.full_product
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.purity_product
#print axioms CQC.Cover.Support.product_from_purity
