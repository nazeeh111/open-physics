import CQC.StripRegion
import CQC.MeasurementStatement
import CQC.Strip1278Row
import CQC.Strip1279Row
import CQC.Strip1280Row
import CQC.Strip1289Row
import CQC.Strip1290Row
import CQC.Strip1291Row
import CQC.Strip1306Row
import CQC.Strip1331Row

/-! Assemble the two developments. Before the split matrix proof for
1281 is imported, exactly one further row is needed for this region. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Combined
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

def twenty : Finset Address := selected.erase 1281

theorem count_twenty : (unverified twenty).card = 1733 := by
  rw [residual_count]
  decide +kernel

theorem checked_twenty : ∀ i ∈ twenty, row i = true := by
  intro i hi
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
  simp only [selected, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Progress.pairedPass 72 (by decide +kernel)
  · exact Progress.pairedPass 1023 (by decide +kernel)
  · exact Progress.pairedPass 1272 (by decide +kernel)
  · exact Progress.pairedPass 1273 (by decide +kernel)
  · exact Progress.pairedPass 1274 (by decide +kernel)
  · exact Progress.pairedPass 1275 (by decide +kernel)
  · exact Progress.pairedPass 1276 (by decide +kernel)
  · exact Progress.pairedPass 1277 (by decide +kernel)
  · exact checked1278
  · exact checked1279
  · exact checked1280
  · exact (ne rfl).elim
  · exact Progress.pairedPass 1282 (by decide +kernel)
  · exact Progress.pairedPass 1288 (by decide +kernel)
  · exact checked1289
  · exact checked1290
  · exact checked1291
  · exact Progress.pairedPass 1297 (by decide +kernel)
  · exact Progress.pairedPass 1298 (by decide +kernel)
  · exact checked1306
  · exact checked1331

theorem assemble (last : row 1281 = true) : AllSelected := by
  intro i hi
  by_cases h : i = 1281
  · rw [h]
    exact last
  exact checked_twenty i (Finset.mem_erase.mpr ⟨h,hi⟩)

theorem final_row : AllSelected ↔ row 1281 = true :=
  ⟨fun h => h 1281 (by decide +kernel), assemble⟩

theorem outside_twenty : passed = true ↔ ∀ i ∈ unverified twenty, row i = true :=
  residual_iff checked_twenty

end CQC.Cover.Boxes.Recorded.Concrete.Combined
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.assemble
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.count_twenty
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.checked_twenty
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.final_row
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Combined.outside_twenty
