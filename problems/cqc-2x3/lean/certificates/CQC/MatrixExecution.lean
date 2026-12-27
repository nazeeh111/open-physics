import CQC.VisitOrder
import CQC.MatrixTable
import CQC.OutputCheck

/-! Executable tests for the ordered matrix data. No execution result is
used as a proof term. Each row is paired with its full recorded entry. -/
namespace CQC.Cover.Boxes.Recorded.MatrixExecution

def run (i : Fin 1753) : Bool :=
  Output.test (Index.entry i) (Enclose.Words.Archive.input i)

theorem correct (i : Fin 1753) :
    run i = Enclose.Words.test (Index.entry i) (Enclose.Words.Archive.input i) :=
  Output.test_eq _ _

theorem sound (i : Fin 1753) (hc : corners (Index.entry i) = true)
    (h : run i = true) : (Index.entry i).Throughout Entry.Matrices :=
  Output.sound (w := Enclose.Words.Archive.input i) hc h

theorem visits (hc : ∀ s ∈ itinerary, ∀ r ∈ s.entries, corners r = true)
    (h : ∀ i, run i = true) : ∀ s ∈ itinerary, ∀ r ∈ s.entries, r.Throughout Entry.Matrices :=
  (Index.exactly (fun r => r.Throughout Entry.Matrices)).mp
    (fun i => sound i ((Index.exactly (fun r => corners r = true)).mpr hc i) (h i))

end CQC.Cover.Boxes.Recorded.MatrixExecution

#print axioms CQC.Cover.Boxes.Recorded.MatrixExecution.correct
#print axioms CQC.Cover.Boxes.Recorded.MatrixExecution.sound
#print axioms CQC.Cover.Boxes.Recorded.MatrixExecution.visits
