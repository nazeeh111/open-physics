import CQC.ArchiveConclusion
import CQC.RectangleWitness

/-! A successful pair of numerical certificates for each recorded
entry supplies both remaining continuous estimates. The fixed
catalogue is a separate hypothesis, independent of the rectangle. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Application

theorem checked_itinerary {lookup : Entry → Option Witness}
    (h : Witness.accepts itinerary lookup = true) :
    TileConditions :=
  Witness.complete itinerary_ok all_corners numerical_ok all_extra all_frame h

theorem checked_record {lookup : Entry → Option Witness}
    (h : Witness.accepts itinerary lookup = true)
    {s : Visit} (hs : s ∈ itinerary) {r : Entry} (hr : r ∈ s.entries) :
    r.Verified := by
  obtain ⟨_,_,ht⟩ := Witness.tested h hs hr
  exact Witness.sufficient (all_corners s hs r hr) (numerical_ok s hs r hr)
    (all_extra s hs r hr) (all_frame s hs r hr) ht

end CQC.Cover.Boxes.Recorded

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Application CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem from_witnesses (atoms : AtomTests) {lookup : Entry → Option Witness}
    (checked : Witness.accepts itinerary lookup = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (h : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd h) + spectral (redB_psd h) - spectral h :=
  from_rectangle_inputs atoms (checked_itinerary checked) ha hb h ht

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.checked_itinerary
#print axioms CQC.Cover.Boxes.Recorded.checked_record
#print axioms CQC.Cover.Support.from_witnesses
