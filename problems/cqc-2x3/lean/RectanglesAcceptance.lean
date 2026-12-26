import CQC.WeylLarge
import CQC.WeylBandProof
import CQC.WeylCatalogProof

/-! Check the two directions on actual catalogue weights and reject two
perturbations before invoking the large finite computations. -/
noncomputable section
namespace CQC.Cover.Weyl.Rectangle.Audit
open CQC.Cover.Boxes.Fixed

def leftTest : Weights := ⟨33312500,-8100000,-9112500⟩
def rightTest : Weights := ⟨27343750,-41250000,-12100000⟩

theorem first_band : leftTest.fits (Direction.left.bound
    ((bandLimit B01.x B01.e).divide (cents 54))
    ((bandLimit B01.z B01.e).divide (cents 54))) := by
  norm_num [Weights.fits,leftTest,Direction.bound,bandLimit,Limit.divide,cents,B01.x,B01.e]

theorem second_band : rightTest.fits (Direction.right.bound
    .unbounded ((bandLimit T01.z 0).divide (cents 44))) := by
  norm_num [Weights.fits,rightTest,Direction.bound,bandLimit,Limit.divide,cents,T01.z]

theorem wrong_sign : ¬ (Weights.mk 33312500 8100000 (-9112500)).fits
    ((bandLimit B01.x B01.e).divide (cents 54)) := by
  norm_num [Weights.fits,bandLimit,Limit.divide,cents,B01.x,B01.e]

theorem wrong_constant : ¬ (Weights.mk 27343751 (-41250000) (-12100000)).fits
    ((bandLimit T01.z 0).divide (cents 44)) := by
  norm_num [Weights.fits,bandLimit,Limit.divide,cents,T01.z]

theorem no_bound : ¬ rightTest.fits Limit.unbounded := by simp [Weights.fits]

end CQC.Cover.Weyl.Rectangle.Audit

#print axioms CQC.Cover.Weyl.Rectangle.main_eq
#print axioms CQC.Cover.Weyl.Rectangle.Check.transfer
#print axioms CQC.Cover.Weyl.Rectangle.prove_check
#print axioms CQC.Cover.Weyl.Rectangle.Large.matrix_sign
#print axioms CQC.Cover.Weyl.Rectangle.Direction.factor_pos
#print axioms CQC.Cover.Weyl.Rectangle.Direction.local_eval
#print axioms CQC.Cover.Weyl.Rectangle.Direction.signed
#print axioms CQC.Cover.Weyl.Rectangle.Pattern.Correct.scale
#print axioms CQC.Cover.Weyl.Rectangle.bundle_encoded
#print axioms CQC.Cover.Weyl.Rectangle.read_scaled
#print axioms CQC.Cover.Weyl.Rectangle.certified_bounded
#print axioms CQC.Cover.Weyl.Rectangle.certified_unbounded
#print axioms CQC.Cover.Weyl.Rectangle.Audit.first_band
#print axioms CQC.Cover.Weyl.Rectangle.Audit.second_band
#print axioms CQC.Cover.Weyl.Rectangle.Audit.wrong_sign
#print axioms CQC.Cover.Weyl.Rectangle.Audit.wrong_constant
#print axioms CQC.Cover.Weyl.Rectangle.Audit.no_bound
#print axioms CQC.Cover.Boxes.Fixed.U01.nSparse
#print axioms CQC.Cover.Boxes.Fixed.U24.dSparse
