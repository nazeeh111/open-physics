import CQC.DiskFar
import CQC.DiskSeed
import CQC.TileLeaves
import CQC.RecordB01

/-! A test on the full first recorded rectangle. The horizontal
interval has positive length and the vertical coordinate is free. -/

namespace CQC.Cover.Boxes.Recorded.SampleDisk
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Vertical.Horizontal

def band : I := ⟨-(unit/2),-(unit/2)+unit/64⟩
def tangentStrip : Strip := ⟨0,unit,0,0,2,unit*69/1000,unit*199/1000,0,0⟩
def check (f : Frame) (i : I) := far f i tangentStrip (.direct (.schur 0))

def sample : Seed :=
  let l := rB01_0001.leaf I.zeroOne I.zeroOne
  ⟨l.x,l.z,square l.z*l.p 0,l.z*l.p 24,l.z*l.p 23,l.p 27,l.p 28,l.p 29,false⟩

set_option maxHeartbeats 50000000
set_option maxRecDepth 32000

theorem accepted : test sample 4 check band = true := by
  decide +kernel

#print axioms accepted

end CQC.Cover.Boxes.Recorded.SampleDisk
