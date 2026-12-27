import CQC.VisitOrder
import CQC.FrameProved
import CQC.RectangleWitness
import CQC.SupportRegions

/-! The original itinerary repeats some entries. The matrix and disk
premises are equivalent to tests on a fixed domain of 1,753 indices. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Index
open CQC.Cover.Application

theorem matrices : MatrixTests ↔ ∀ i, (entry i).Throughout Entry.Matrices :=
  (exactly (fun r => r.Throughout Entry.Matrices)).symm

theorem disks : DiskTests ↔ ∀ i, (entry i).Throughout Entry.Supports :=
  (exactly (fun r => r.Throughout Entry.Supports)).symm

abbrev Plan := Fin 1753 → Option Witness

def passes (plan : Plan) : Bool :=
  decide (∀ i, Witness.present (entry i) (plan i) = true)

theorem at_index {plan : Plan} (h : passes plan = true) (i : Fin 1753) :
    ∃ w, plan i = some w ∧ Witness.test (entry i) w = true := by
  rw [passes,decide_eq_true_eq] at h
  have ok := h i
  cases e : plan i with
  | none => rw [e,Witness.present] at ok; cases ok
  | some w =>
    rw [e,Witness.present] at ok
    exact ⟨w,rfl,ok⟩

theorem missing {plan : Plan} {i : Fin 1753} (e : plan i = none) : passes plan = false := by
  cases h : passes plan with
  | false => rfl
  | true =>
    obtain ⟨_,he,_⟩ := at_index h i
    rw [e] at he
    cases he

theorem tiles {plan : Plan} (h : passes plan = true) : TileConditions := by
  have ok : ∀ s ∈ itinerary, ∀ r ∈ s.entries, ∃ w, Witness.test r w = true := by
    apply (exactly (fun r => ∃ w, Witness.test r w = true)).mp
    intro i
    obtain ⟨w,_,hw⟩ := at_index h i
    exact ⟨w,hw⟩
  refine tile_conditions itinerary_ok ?_
  intro s hs r hr
  obtain ⟨w,hw⟩ := ok s hs r hr
  exact Witness.sufficient (all_corners s hs r hr) (numerical_ok s hs r hr)
    (all_extra s hs r hr) (all_frame s hs r hr) hw

end CQC.Cover.Boxes.Recorded.Index

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Application CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem by_index (atoms : AtomTests) {plan : Index.Plan} (h : Index.passes plan = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  from_rectangle_inputs atoms (Index.tiles h) ha hb hm ht

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Index.matrices
#print axioms CQC.Cover.Boxes.Recorded.Index.disks
#print axioms CQC.Cover.Boxes.Recorded.Index.at_index
#print axioms CQC.Cover.Boxes.Recorded.Index.missing
#print axioms CQC.Cover.Boxes.Recorded.Index.tiles
#print axioms CQC.Cover.Support.by_index
