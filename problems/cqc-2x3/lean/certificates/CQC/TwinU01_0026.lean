import CQC.AddressU01At0026
import CQC.AtDiskU01_0026

namespace CQC.Cover.Boxes.Recorded.TwinU01_0026
open Enclose.Words.AtU01_0026

/-- Both equalities used in the expanded form of the finite test. -/
theorem success :
    Enclose.Words.test (Index.entry address) (Enclose.Words.Archive.input address) = true ∧
      (Sweep.Ordered.pair address).run (Index.entry address) = true :=
  ⟨Enclose.Words.AtU01_0026.success,Sweep.AtU01_0026.success⟩

end CQC.Cover.Boxes.Recorded.TwinU01_0026
#print axioms CQC.Cover.Boxes.Recorded.TwinU01_0026.success
