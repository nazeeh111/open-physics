import CQC.DiskPairU01_0026Front
import CQC.DiskPairU01_0026Back

set_option maxHeartbeats 320000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep

def pairU01_0026 : PairProof :=
  ⟨directionU01_0026Back, some directionU01_0026Front⟩

theorem pairU01_0026_ok : pairU01_0026.run rU01_0026 = true := by
  change (directionU01_0026Back.run rU01_0026 true &&
    directionU01_0026Front.run rU01_0026 false) = true
  rw [Bool.and_eq_true]
  exact ⟨directionU01_0026Back_ok, directionU01_0026Front_ok⟩

theorem rowsU01_0026 : Fifth.twoRows rU01_0026 = true := by
  decide +kernel

theorem diskU01_0026 : rU01_0026.Throughout Entry.Supports :=
  PairProof.valid (fun _ => rowsU01_0026) pairU01_0026_ok

#print axioms pairU01_0026_ok
#print axioms rowsU01_0026
#print axioms diskU01_0026

end CQC.Cover.Boxes.Recorded.Sweep
