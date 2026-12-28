import CQC.RecordB01
import CQC.OutputCheck

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

noncomputable section
namespace CQC.Cover.Boxes.Enclose.ReplayB01_0073
open CQC.Cover.Grid Recorded

def order {n : ℕ} (l : List (Fin n)) : List (Elimination.Pivot (Fin n)) :=
  l.map (fun i => ⟨i,fun _ _ => false⟩)

def plan0 : Steps 5 9 :=
  ⟨8,8,0,0,![![order [4,1,2,3,0],order [4,1,2,3,0],order [4,1,2,3,0]],
    ![order [4,1,2,3,0],order [4,1,2,3,0],order [4,2,1,3,0]],
    ![order [4,2,3,1,0],order [4,2,3,1,0],order [4,2,3,1,0]]],
    ![![order [7,8,6,5,0,1,4,2,3],order [7,8,6,5,0,1,4,2,3],order [8,7,6,5,0,1,4,2,3]],
    ![order [7,8,6,5,1,0,4,2,3],order [7,8,6,5,1,0,4,2,3],order [8,7,6,5,0,1,4,2,3]],
    ![order [7,8,6,5,1,0,4,2,3],order [7,8,6,5,1,0,4,2,3],order [8,7,6,5,1,0,4,2,3]]]⟩

def tree : Cuts (Steps 5 9) := (.leaf plan0)

def datum := rB01_0073.leaf I.zeroOne I.zeroOne

def system := Output.prepareB (fun i => ⟨datum.p i⟩) ⟨datum.x⟩ ⟨datum.z⟩
    (Output.curveD datum.x plan0.nx) (Output.curveE datum.x plan0.nx)
    (Output.curveD datum.z plan0.nz) (Output.curveE datum.z plan0.nz)
    (fun i j => ⟨Scaling.bounded rB01_0073 datum false i j⟩)
    (fun i j => ⟨Scaling.bounded rB01_0073 datum true i j⟩)

def small : Table (Fin 5) := fun i j => (Output.leftB system i j).jet
def large : Table (Fin 9) := fun i j => (Output.rightB system i j).jet

theorem combine (a : passes small plan0.low = true) (b : passes large plan0.high = true) :
    tree.verify (fun s u v => runB rB01_0073 s (rB01_0073.leaf u v)) = true := by
  have h : Scaling.allowB rB01_0073 datum = true ∧ Enclose.valid datum.x ∧ Enclose.valid datum.z := by decide +kernel
  change runB rB01_0073 plan0 datum = true
  rw [Output.runB_eq, Output.runB, if_pos h]
  simp only [Output.columns_eq, Output.atom_eq, Output.testB, Output.ok,
    Stored.test_eq, Bool.and_eq_true]
  exact ⟨a,b⟩

#print axioms combine

end CQC.Cover.Boxes.Enclose.ReplayB01_0073
