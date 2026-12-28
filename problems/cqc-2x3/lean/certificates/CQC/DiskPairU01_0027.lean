import CQC.DiskPairU01_0027Front
import CQC.DiskPairU01_0027Back

set_option maxHeartbeats 320000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep

def pairU01_0027 : PairProof :=
  ⟨directionU01_0027Back, some directionU01_0027Front⟩

theorem pairU01_0027_ok : pairU01_0027.run rU01_0027 = true := by
  change (directionU01_0027Back.run rU01_0027 true &&
    directionU01_0027Front.run rU01_0027 false) = true
  rw [Bool.and_eq_true]
  exact ⟨directionU01_0027Back_ok, directionU01_0027Front_ok⟩

theorem rowsU01_0027 : Fifth.twoRows rU01_0027 = true := by
  decide +kernel

theorem diskU01_0027 : rU01_0027.Throughout Entry.Supports :=
  PairProof.valid (fun _ => rowsU01_0027) pairU01_0027_ok

#print axioms pairU01_0027_ok
#print axioms rowsU01_0027
#print axioms diskU01_0027

end CQC.Cover.Boxes.Recorded.Sweep
