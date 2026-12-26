import CQC.AssembleCertificate
import CQC.ComparisonInputs
import CQC.WeylSquareCheck

/-! Unrestricted conclusion with a fixed list of qutrit tests
and scalar tile conditions. The data and their checks remain
explicit hypotheses of this theorem. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Boxes CQC.Entropy
open scoped Matrix ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem all_from_tiles {T : ι → BAtom} {U : κ → UAtom}
    (small : ∀ i j, j ≤ i → Weyl.Square.Suffices i j)
    (low : Weyl.Test 0) (high : Weyl.Test (1/20))
    (bounded : ∀ i, (T i).Test) (unbounded : ∀ i, (U i).Test)
    (tiles : TileTests T U) {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  all_from_comparisons (Weyl.Square.ten small) low high
    (check_tiles bounded unbounded tiles) hp hs

end CQC.Cover.Application
