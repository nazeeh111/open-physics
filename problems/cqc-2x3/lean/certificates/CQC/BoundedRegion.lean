import CQC.MatrixB01At0073
import CQC.DiskPairB01_0073
import CQC.ClosedEntry

/-! The original bounded rectangle B01_0073 at every admissible point. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.SampleB01_0073
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536

theorem verified : rB01_0073.Verified := by
  refine Entry.verified_two ?_ ?_ ?_ ?_
    Enclose.ReplayB01_0073.through Sweep.diskB01_0073
  all_goals decide +kernel

theorem coordinates {Q R : Setting} {M : Mat AB}
    (hx : smallMean Q R M ∈ Set.Icc (26218159/100000000) (26615565/100000000))
    (hz : largeMean Q R M ∈ Set.Icc (27666666/100000000) (28333333/100000000)) :
    rB01_0073.Covers Q R M := by
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 26218159) (Geometry.coord 26615565) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 27666666) (Geometry.coord 28333333)
  norm_num [Geometry.coord] at hx hz ⊢
  exact ⟨hx,hz⟩

#print axioms verified
#print axioms coordinates

end CQC.Cover.Boxes.Recorded.SampleB01_0073
