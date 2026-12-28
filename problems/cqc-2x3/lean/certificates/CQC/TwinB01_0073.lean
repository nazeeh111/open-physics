import CQC.AddressB01At0073
import CQC.AtDiskB01_0073

namespace CQC.Cover.Boxes.Recorded.TwinB01_0073
open Enclose.Words.AtB01_0073

/-- Both equalities used in the expanded form of the finite test. -/
theorem success :
    Enclose.Words.test (Index.entry address) (Enclose.Words.Archive.input address) = true ∧
      (Sweep.Ordered.pair address).run (Index.entry address) = true :=
  ⟨Enclose.Words.AtB01_0073.success,Sweep.AtB01_0073.success⟩

end CQC.Cover.Boxes.Recorded.TwinB01_0073
#print axioms CQC.Cover.Boxes.Recorded.TwinB01_0073.success
