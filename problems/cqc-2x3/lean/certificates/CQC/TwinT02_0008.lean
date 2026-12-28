import CQC.AddressT02At0008
import CQC.AtDiskT02_0008

namespace CQC.Cover.Boxes.Recorded.TwinT02_0008
open Enclose.Words.AtT02_0008

/-- Both equalities used in the expanded form of the finite test. -/
theorem success :
    Enclose.Words.test (Index.entry address) (Enclose.Words.Archive.input address) = true ∧
      (Sweep.Ordered.pair address).run (Index.entry address) = true :=
  ⟨Enclose.Words.AtT02_0008.success,Sweep.AtT02_0008.success⟩

end CQC.Cover.Boxes.Recorded.TwinT02_0008
#print axioms CQC.Cover.Boxes.Recorded.TwinT02_0008.success
