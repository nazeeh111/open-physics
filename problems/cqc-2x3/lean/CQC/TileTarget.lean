import CQC.AssembleConclusion
import CQC.TileLabels

/-! The concrete all-rank implication. The only tests on arbitrary
qutrits are the fixed catalogue. All point-dependent hypotheses are
expressed in real scalar coordinates. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Boxes CQC.Cover.Boxes.Fixed CQC.Entropy
open scoped Matrix ComplexOrder

def TileConditions := TileTests BoundedLabel.atom FreeLabel.atom

structure AtomTests : Prop where
  bounded : ∀ i : BoundedLabel, i.claim
  free : ∀ i : FreeLabel, i.claim

theorem AtomTests.checks (h : AtomTests) (tiles : TileConditions) : Boxes.Checks :=
  check_tiles (B := BoundedLabel.atom) (U := FreeLabel.atom)
    (fun i => i.readback.mpr (h.bounded i)) (fun i => i.readback.mpr (h.free i)) tiles

theorem all_from_catalogue
    (small : ∀ i j, j ≤ i → Weyl.Square.Suffices i j)
    (low : Weyl.Test 0) (high : Weyl.Test (1/20))
    (atoms : AtomTests) (tiles : TileConditions)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  all_from_tiles (T := BoundedLabel.atom) (U := FreeLabel.atom) small low high
    (fun i => i.readback.mpr (atoms.bounded i))
    (fun i => i.readback.mpr (atoms.free i))
    (show TileTests BoundedLabel.atom FreeLabel.atom from tiles) hp hs

theorem relative_from_catalogue
    (small : ∀ i j, j ≤ i → Weyl.Square.Suffices i j)
    (low : Weyl.Test 0) (high : Weyl.Test (1/20))
    (atoms : AtomTests) (tiles : TileConditions)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    (Relative.rate Q R M / (1+Relative.rate Q R M))*quantum M ≤ defect Q R M :=
  relative_from_comparisons (Weyl.Square.ten small) low high (atoms.checks tiles) hp hs

end CQC.Cover.Application
