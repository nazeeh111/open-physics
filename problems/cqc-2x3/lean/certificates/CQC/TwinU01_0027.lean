import CQC.AddressU01At0027
import CQC.AtDiskU01_0027

namespace CQC.Cover.Boxes.Recorded.TwinU01_0027
open Enclose.Words.AtU01_0027

/-- Both equalities used in the expanded form of the finite test. -/
theorem success :
    Enclose.Words.test (Index.entry address) (Enclose.Words.Archive.input address) = true ∧
      (Sweep.Ordered.pair address).run (Index.entry address) = true :=
  ⟨Enclose.Words.AtU01_0027.success,Sweep.AtU01_0027.success⟩

end CQC.Cover.Boxes.Recorded.TwinU01_0027
#print axioms CQC.Cover.Boxes.Recorded.TwinU01_0027.success
