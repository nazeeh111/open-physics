import CQC.RecordB01
import CQC.RecordU01
import CQC.RecordT01
import CQC.BoundLeaf

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

namespace CQC.Cover.Boxes.Enclose.Pilot
open CQC.Cover.Grid Recorded

def b := rB01_0001.leaf I.zeroOne I.zeroOne
def u := rU01_0001.leaf I.zeroOne I.zeroOne
def t := rT01_0002.leaf I.zeroOne I.zeroOne

theorem guardB : Scaling.allowB rB01_0001 b = true ∧ valid b.x ∧ valid b.z := by decide +kernel
theorem guardU : common rU01_0001 u ∧ valid u.z ∧ joint u.x u.z := by decide +kernel
theorem guardT : common rT01_0002 t := by decide +kernel
theorem rejectB : ¬ valid (J.integer 1) := by decide +kernel
theorem rejectJoint : ¬ joint (J.integer 0) (J.integer 1) := by decide +kernel

#print axioms guardB
#print axioms guardU
#print axioms guardT
#print axioms rejectB
#print axioms rejectJoint

end CQC.Cover.Boxes.Enclose.Pilot
