import CQC.DiskPairB01_0073Front
import CQC.DiskPairB01_0073Back

set_option maxHeartbeats 320000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep

def pairB01_0073 : PairProof :=
  ⟨directionB01_0073Back, some directionB01_0073Front⟩

theorem pairB01_0073_ok : pairB01_0073.run rB01_0073 = true := by
  change (directionB01_0073Back.run rB01_0073 true &&
    directionB01_0073Front.run rB01_0073 false) = true
  rw [Bool.and_eq_true]
  exact ⟨directionB01_0073Back_ok, directionB01_0073Front_ok⟩

theorem diskB01_0073 : rB01_0073.Throughout Entry.Supports := by
  refine PairProof.valid ?_ pairB01_0073_ok
  change Kind.bounded = Kind.unrestricted → _
  intro h
  cases h

#print axioms pairB01_0073_ok
#print axioms diskB01_0073

end CQC.Cover.Boxes.Recorded.Sweep
