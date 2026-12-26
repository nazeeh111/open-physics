import CQC.TileTarget

noncomputable section
namespace CQC.TileAudit
open CQC.Cover CQC.Cover.Boxes CQC.Cover.Boxes.Fixed CQC.Cover.Application
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

example : Fintype.card BoundedLabel = 44 := by decide +kernel
example : Fintype.card FreeLabel = 33 := by decide +kernel
example : BoundedLabel.B01.atom.Test ↔ B01.statement := BoundedLabel.B01.readback
example : FreeLabel.T09.atom.Test ↔ T09.statement := FreeLabel.T09.readback
example : FreeLabel.U24.atom.Test ↔ U24.statement := FreeLabel.U24.readback

example : Weight.Valid ⟨0,0,2⟩ := by norm_num [Weight.Valid]
example : Weight.Valid ⟨1,-2,4⟩ := by norm_num [Weight.Valid]
example : ¬ Weight.Valid ⟨0,1,2⟩ := by norm_num [Weight.Valid]

example (s : ∀ i j, j ≤ i → Weyl.Square.Suffices i j)
    (lo : Weyl.Test 0) (hi : Weyl.Test (1/20))
    (a : AtomTests) (t : TileConditions)
    (Q R : Setting) (M : Mat AB) (hp : paired Q R) (hs : State M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  (all_from_catalogue s lo hi a t hp hs).2.1

end CQC.TileAudit

#print axioms CQC.Cover.Boxes.Plan.trial_row
#print axioms CQC.Cover.Boxes.Plan.initial_form
#print axioms CQC.Cover.Boxes.Bounded.Valid.both
#print axioms CQC.Cover.Boxes.FreePlan.Valid.both
#print axioms CQC.Cover.Boxes.TailPlan.Valid.one
#print axioms CQC.Cover.Boxes.Local.atPoint
#print axioms CQC.Cover.Application.AtomTests.checks
#print axioms CQC.Cover.Application.all_from_catalogue
#print axioms CQC.Cover.Application.relative_from_catalogue
