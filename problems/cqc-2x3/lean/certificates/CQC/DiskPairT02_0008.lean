import CQC.DiskPairT02_0008Back

set_option maxHeartbeats 900000000
set_option maxRecDepth 65536
namespace CQC.Cover.Boxes.Recorded.Sweep

def pairT02_0008 : PairProof :=
  ⟨directionT02_0008Back, none⟩

theorem pairT02_0008_ok : pairT02_0008.run rT02_0008 = true := by
  change (directionT02_0008Back.run rT02_0008 true &&
    decide (rT02_0008.kind = .tail)) = true
  rw [Bool.and_eq_true]
  exact ⟨directionT02_0008Back_ok, by decide +kernel⟩

theorem diskT02_0008 : rT02_0008.Throughout Entry.Supports := by
  refine PairProof.valid ?_ pairT02_0008_ok
  change Kind.tail = Kind.unrestricted → _
  intro h
  cases h

#print axioms pairT02_0008_ok
#print axioms diskT02_0008

end CQC.Cover.Boxes.Recorded.Sweep
