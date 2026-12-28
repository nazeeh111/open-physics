import CQC.MatrixT02At0008
import CQC.DiskPairT02_0008
import CQC.ClosedEntry

/-! The original tail rectangle T02_0008 at every admissible point. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.SampleT02_0008
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536

theorem verified : rT02_0008.Verified := by
  refine Entry.verified_two ?_ ?_ ?_ ?_
    Enclose.ReplayT02_0008.through Sweep.diskT02_0008
  all_goals decide +kernel

theorem coordinates {Q R : Setting} {M : Mat AB}
    (hx : smallMean Q R M ∈ Set.Icc 0 (3642342/100000000))
    (hz : largeMean Q R M ∈ Set.Icc (92810368/100000000) (93184229/100000000)) :
    rT02_0008.Covers Q R M := by
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 3642342) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 92810368) (Geometry.coord 93184229)
  norm_num [Geometry.coord] at hx hz ⊢
  exact ⟨hx,hz⟩

#print axioms verified
#print axioms coordinates

end CQC.Cover.Boxes.Recorded.SampleT02_0008
