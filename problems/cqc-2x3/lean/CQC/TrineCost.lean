import CQC.TrineStructure
import CQC.TrineAggregate

/-! Dephasing in the qutrit basis replaces each two-dimensional
block by its diagonal. The entropy of the sector weights cancels.
The calculation uses the full complex state in an arbitrary logical
qubit basis. -/
open Matrix Finset CQC.Entropy CQC.Cover.Physical
open scoped ComplexConjugate Matrix ComplexOrder
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 2800000

theorem rearrange {J K : Type*} [Fintype J] [Fintype K]
    (e : J × K ≃ AB) (p : AB → ℝ) (q : J → K → ℝ)
    (h : ∀ i j, q i j = p (e (i,j))) :
    (∑ i, bits (q i)) = bits p := by
  let g := fun i => p i * Real.log (p i)
  have a := Equiv.sum_comp e g
  rw [Fintype.sum_prod_type] at a
  simpa only [bits,entropy,h,g,sum_neg_distrib,← sum_div] using
    congrArg (fun x : ℝ => -x/Real.log 2) a

namespace Displays
variable {M : Mat AB} {F : Setting} {π : Perm} {D : Fin 3 → Sector}
variable (H : Displays M F π D)
include H

theorem conditional_entropy :
    (∑ j, vonNeumann (condA F.second M j)) =
    ∑ j, bits (observed 1 (D j).kernel) := by
  calc
    _ = ∑ j, bits (observed F.first (condA F.second M j)) := by
      apply sum_congr rfl
      intro j _
      exact diag_entropy _ (condA_psd _ H.state.1 _) (H.conditional_diagonal j)
    _ = bits (observed (basisPair F) M) := by
      apply rearrange colsAB
      intro i j
      rw [observed,condA_coordinates F]
      rfl
    _ = _ := (rearrange (order π) (observed (basisPair F) M)
      (fun j => observed 1 (D j).kernel) (fun j i => (H.diagonal j i).symm)).symm

theorem dephasing :
    (∑ j, vonNeumann (condA F.second M j)) - vonNeumann M =
      (∑ j, (D j).weight * available (D j).m (D j).s)/Real.log 2 := by
  rw [H.conditional_entropy,H.entropy,← sum_sub_distrib,sum_div]
  exact sum_congr rfl (fun j _ => (D j).entropy_increase (H.positive j))

theorem information_split {Q : Setting} (hQ : Q.second = F.second) :
    quantum M = firstCapacity Q M +
       (∑ j, (D j).weight*available (D j).m (D j).s)/Real.log 2 := by
  rw [quantum,H.second_entropy Q hQ,firstCapacity,hQ,← H.dephasing]
  ring

#print axioms rearrange
#print axioms conditional_entropy
#print axioms dephasing
#print axioms information_split
end Displays
end CQC.Trine
