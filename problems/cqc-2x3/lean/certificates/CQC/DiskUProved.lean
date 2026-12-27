import CQC.DiskURows
import CQC.DiskUFront
import CQC.DiskUBack

/-! The first unrestricted rectangle, including all interior means
with arbitrarily small first coordinate. -/
namespace CQC.Cover.Boxes.Recorded.Sweep

theorem first_unrestricted_disk : rU01_0001.Throughout Entry.Supports :=
  Cell.supports (fun _ => uRows) uBack_pass (fun _ => uFront_pass)

#print axioms first_unrestricted_disk

end CQC.Cover.Boxes.Recorded.Sweep
