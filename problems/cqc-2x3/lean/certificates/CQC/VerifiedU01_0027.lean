import CQC.MatrixU01At0027
import CQC.DiskPairU01_0027
import CQC.ClosedEntry

/-! The original unrestricted rectangle U01_0027 at every admissible point. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.SampleU01_0027
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536

theorem verified : rU01_0027.Verified := by
  refine Entry.verified_two ?_ ?_ ?_ ?_
    Enclose.ReplayU01_0027.through Sweep.diskU01_0027
  all_goals decide +kernel

theorem coordinates {Q R : Setting} {M : Mat AB}
    (hx : smallMean Q R M ∈ Set.Icc (4000000/100000000) (8000000/100000000))
    (hz : largeMean Q R M ∈ Set.Icc (37500000/100000000) (40000000/100000000)) :
    rU01_0027.Covers Q R M := by
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 4000000) (Geometry.coord 8000000) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 37500000) (Geometry.coord 40000000)
  norm_num [Geometry.coord] at hx hz ⊢
  exact ⟨hx,hz⟩

#print axioms verified
#print axioms coordinates

end CQC.Cover.Boxes.Recorded.SampleU01_0027
