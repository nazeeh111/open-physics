import CQC.RecordU01
import CQC.OutputCheck

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayU01_0027
open CQC.Cover.Grid Recorded

def order {n : ℕ} (l : List (Fin n)) : List (Elimination.Pivot (Fin n)) :=
  l.map (fun i => ⟨i,fun _ _ => false⟩)

def plan0 : Steps 5 8 :=
  ⟨8,10,10,10,![![order [2,4,1,3,0],order [2,4,1,3,0],order [4,2,1,3,0]],
    ![order [2,4,1,3,0],order [2,4,1,3,0],order [4,2,1,3,0]],
    ![order [2,4,1,3,0],order [2,4,1,3,0],order [2,4,1,3,0]]],
    ![![order [7,5,6,2,1,0,3,4],order [7,5,6,2,0,3,4,1],order [0,5,6,2,1,7,3,4]],
    ![order [7,5,6,2,1,3,0,4],order [7,5,6,2,0,3,4,1],order [0,5,6,2,1,7,3,4]],
    ![order [7,5,6,2,1,3,4,0],order [7,5,6,2,0,3,4,1],order [0,5,6,2,1,3,7,4]]]⟩

def tree : Cuts (Steps 5 8) := (.leaf plan0)

def datum := rU01_0027.leaf I.zeroOne I.zeroOne

def system := Output.prepareU (fun i => ⟨datum.p i⟩) ⟨datum.x⟩ ⟨datum.z⟩
    (Output.curveD datum.x plan0.nx) (Output.curveE datum.x plan0.nx)
    (Output.curveD datum.z plan0.nz) (Output.curveE datum.z plan0.nz)
    (Output.curveW datum.x datum.z plan0.nw) (Output.curveW datum.z datum.x plan0.nr)
    ⟨Scaling.mixedValue rU01_0027 datum⟩
    (fun i j => ⟨Scaling.free rU01_0027 datum false i j⟩)
    (fun i j => ⟨Scaling.free rU01_0027 datum true i j⟩)

def small : Table (Fin 5) := fun i j => (Output.leftU system ⟨datum.x⟩ i j).jet
def large : Table (Fin 8) := fun i j => (Output.rightU system i j).jet

theorem combine (a : passes small plan0.low = true) (b : passes large plan0.high = true) :
    tree.verify (fun s u v => runU rU01_0027 s (rU01_0027.leaf u v)) = true := by
  have h : Enclose.common rU01_0027 datum ∧ Enclose.valid datum.z ∧ Enclose.joint datum.x datum.z := by decide +kernel
  change runU rU01_0027 plan0 datum = true
  rw [Output.runU_eq, Output.runU, if_pos h]
  simp only [Output.columns_eq, Output.atom_eq, Output.testU, Output.ok,
    Stored.test_eq, Bool.and_eq_true]
  exact ⟨a,b⟩

#print axioms combine

end CQC.Cover.Boxes.Enclose.ReplayU01_0027
