import CQC.DiskPairU01_0011Front
import CQC.DiskPairU01_0011Back

set_option maxHeartbeats 320000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep

def pairU01_0011 : PairProof :=
  ⟨directionU01_0011Back, some directionU01_0011Front⟩

theorem pairU01_0011_ok : pairU01_0011.run rU01_0011 = true := by
  change (directionU01_0011Back.run rU01_0011 true &&
    directionU01_0011Front.run rU01_0011 false) = true
  rw [Bool.and_eq_true]
  exact ⟨directionU01_0011Back_ok, directionU01_0011Front_ok⟩

theorem rowsU01_0011 : Fifth.twoRows rU01_0011 = true := by
  decide +kernel

theorem diskU01_0011 : rU01_0011.Throughout Entry.Supports :=
  PairProof.valid (fun _ => rowsU01_0011) pairU01_0011_ok

#print axioms pairU01_0011_ok
#print axioms rowsU01_0011
#print axioms diskU01_0011

end CQC.Cover.Boxes.Recorded.Sweep
