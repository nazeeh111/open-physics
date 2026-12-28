import CQC.VisitOrder
import CQC.MatrixTable
import CQC.WordPlan
import CQC.MatrixU01At0026

/-! Verify the input word, the two decoded pivot tables and the actual
entry index before using the calculation on the named rectangle. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
noncomputable section
namespace CQC.Cover.Boxes.Enclose.Words.AtU01_0026
open CQC.Cover.Boxes.Recorded

def address : Fin 1753 := 1297
def lowWord : ℕ := 0x31420314203142031240314203142031240314203142
def highWord : ℕ := 0x743126501430265704312657437126501430265740312657437126501430265740312657
def packed : Input := ⟨8,9,10,10,.leaf lowWord highWord⟩

theorem record_eq : Index.entry address = rU01_0026 := rfl

theorem input_eq : Archive.input address = packed := rfl

theorem low_eq : pivots 5 lowWord = ReplayU01_0026.plan0.low := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem high_eq : pivots 8 highWord = ReplayU01_0026.plan0.high := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem decode_eq : decode .unrestricted packed = .unrestricted ReplayU01_0026.tree := by
  simp only [decode,packed,cuts,low_eq,high_eq]
  rfl

theorem success : test (Index.entry address) (Archive.input address) = true := by
  rw [record_eq,input_eq,test,show rU01_0026.kind = .unrestricted from rfl,
      decode_eq,check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,ReplayU01_0026.complete⟩

end CQC.Cover.Boxes.Enclose.Words.AtU01_0026
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0026.record_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0026.input_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0026.low_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0026.high_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0026.decode_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtU01_0026.success
