import CQC.VisitOrder
import CQC.MatrixTable
import CQC.WordPlan
import CQC.MatrixU01At0001

/-! An individual proof on the archived input. The comparison includes
the address, every series length, and all eighteen pivot orders. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
noncomputable section
namespace CQC.Cover.Boxes.Enclose.Words.AtU01_0001
open CQC.Cover.Boxes.Recorded

def address : Fin 1753 := 1272
def lowWord : ℕ := 0x031240312403124031240312403124031240312403124
def highWord : ℕ := 0x430162574301625743016257430162574301625743016257430162574301625743016257
def packed : Input := ⟨2,4,4,4,.leaf lowWord highWord⟩

theorem record_eq : Index.entry address = rU01_0001 := rfl

theorem input_eq : Archive.input address = packed := rfl

theorem low_eq : pivots 5 lowWord = ReplayU01_0001.plan0.low := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem high_eq : pivots 8 highWord = ReplayU01_0001.plan0.high := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem decode_eq : decode .unrestricted packed = .unrestricted ReplayU01_0001.tree := by
  simp only [decode,packed,cuts,low_eq,high_eq]
  rfl

theorem success : test (Index.entry address) (Archive.input address) = true := by
  rw [record_eq,input_eq,test,show rU01_0001.kind = .unrestricted from rfl,
      decode_eq,check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,ReplayU01_0001.complete⟩

end CQC.Cover.Boxes.Enclose.Words.AtU01_0001
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0001.record_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0001.input_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0001.low_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0001.high_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0001.decode_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0001.success
