import CQC.VisitOrder
import CQC.MatrixTable
import CQC.WordPlan
import CQC.MatrixT02At0008

/-! An individual proof on the archived input. The comparison includes
the address, every series length, and all eighteen pivot orders. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
noncomputable section
namespace CQC.Cover.Boxes.Enclose.Words.AtT02_0008
open CQC.Cover.Boxes.Recorded

def address : Fin 1753 := 1023
def lowWord : ℕ := 0x302130213021302130213021302130213021
def highWord : ℕ := 0x435201435201435201435201435201435201435201435201435201
def packed : Input := ⟨8,0,0,151,.leaf lowWord highWord⟩

theorem record_eq : Index.entry address = rT02_0008 := rfl

theorem input_eq : Archive.input address = packed := rfl

theorem low_eq : pivots 4 lowWord = ReplayT02_0008.plan0.low := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem high_eq : pivots 6 highWord = ReplayT02_0008.plan0.high := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem decode_eq : decode .tail packed = .tail ReplayT02_0008.tree := by
  simp only [decode,packed,cuts,low_eq,high_eq]
  rfl

theorem success : test (Index.entry address) (Archive.input address) = true := by
  rw [record_eq,input_eq,test,show rT02_0008.kind = .tail from rfl,
      decode_eq,check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,ReplayT02_0008.complete⟩

end CQC.Cover.Boxes.Enclose.Words.AtT02_0008
#print axioms CQC.Cover.Boxes.Enclose.Words.AtT02_0008.record_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtT02_0008.input_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtT02_0008.low_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtT02_0008.high_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtT02_0008.decode_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtT02_0008.success
