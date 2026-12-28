import CQC.UniformInformation
import CQC.ClosedAxis
import CQC.RectProved
import CQC.VerifiedU01_0026
import CQC.VerifiedU01_0027

/-! A closed strip, with a single combined information estimate
on the two adjacent rectangles. The line z = 3/8 belongs to both. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Adjacent
open CQC.Cover.Application CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

theorem variance {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (1/25) (2/25))
    (hz : largeMean Q R M ∈ Set.Icc (7/20) (2/5)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  have a : smallMean Q R M ∈ Set.Icc (4000000/100000000) (8000000/100000000) := by
    norm_num at hx ⊢
    exact hx
  rcases le_total (largeMean Q R M) (3/8) with h|h
  · have b : largeMean Q R M ∈ Set.Icc (35000000/100000000) (37500000/100000000) := by
      norm_num
      exact ⟨hz.1,h⟩
    exact Entry.quantitative_closed verified_atoms SampleU01_0026.verified hp hs
      (SampleU01_0026.coordinates a b)
  have b : largeMean Q R M ∈ Set.Icc (37500000/100000000) (40000000/100000000) := by
    norm_num
    exact ⟨h,hz.2⟩
  exact Entry.quantitative_closed verified_atoms SampleU01_0027.verified hp hs
    (SampleU01_0027.coordinates a b)

theorem information {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (1/25) (2/25))
    (hz : largeMean Q R M ∈ Set.Icc (7/20) (2/5)) :
    (21/6250000000021) * quantum M ≤ defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M) := by
  have h := CQC.Cover.Relative.uniform hs (by norm_num : (0:ℝ) ≤ 1/400000000)
    (by norm_num : (0:ℝ) ≤ 1/25) (by norm_num : (2:ℝ)/5 ≤ 1)
    hx.1 hz.2 (variance hp hs hx hz)
  have rate : (21/6250000000021) * quantum M ≤ defect Q R M := by
    norm_num at h ⊢
    exact h
  have k : (0:ℝ) < 21/6250000000021 := by norm_num
  exact ⟨rate,sub_nonneg.mp ((mul_nonneg k.le (subadditivity hs).1).trans rate),
    product_of_rate hs k rate⟩

end CQC.Cover.Boxes.Recorded.Adjacent
#print axioms CQC.Cover.Boxes.Recorded.Adjacent.variance
#print axioms CQC.Cover.Boxes.Recorded.Adjacent.information
