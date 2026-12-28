import CQC.VisitOrder
import CQC.MatrixTable
import CQC.WordPlan
import CQC.MatrixB01At0073

/-! Verify the input word, the two decoded pivot tables and the actual
entry index before using the calculation on the named rectangle. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
noncomputable section
namespace CQC.Cover.Boxes.Enclose.Words.AtB01_0073
open CQC.Cover.Boxes.Recorded

def address : Fin 1753 := 72
def lowWord : ℕ := 0x13240132401324031240321403214032140321403214
def highWord : ℕ := 0x324015678324015687324015687324105678324015687324015687324105678324105687324105687
def packed : Input := ⟨8,8,0,0,.leaf lowWord highWord⟩

theorem record_eq : Index.entry address = rB01_0073 := rfl

theorem input_eq : Archive.input address = packed := rfl

theorem low_eq : pivots 5 lowWord = ReplayB01_0073.plan0.low := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem high_eq : pivots 9 highWord = ReplayB01_0073.plan0.high := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem decode_eq : decode .bounded packed = .bounded ReplayB01_0073.tree := by
  simp only [decode,packed,cuts,low_eq,high_eq]
  rfl

theorem success : test (Index.entry address) (Archive.input address) = true := by
  rw [record_eq,input_eq,test,show rB01_0073.kind = .bounded from rfl,
      decode_eq,check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,ReplayB01_0073.complete⟩

end CQC.Cover.Boxes.Enclose.Words.AtB01_0073
#print axioms CQC.Cover.Boxes.Enclose.Words.AtB01_0073.record_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtB01_0073.input_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtB01_0073.low_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtB01_0073.high_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtB01_0073.decode_eq
#print axioms CQC.Cover.Boxes.Enclose.Words.AtB01_0073.success
