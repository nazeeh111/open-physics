import CQC.TestColumn

/-! Compare dephasing of a whole state with dephasing of its qubit
columns. Everything is expressed in the product frame containing
the dephasing axis and the retained qutrit readout. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Entropy
open scoped Matrix ComplexOrder

def crossedLoss (Q : Setting) (M : Mat AB) :=
  quantum M - (Fair.labelInfo Q.first M + Fair.ensembleInfo Q.second M -
    mutualBits (bornTable Q M))

def phaseCost (Q : Setting) (M : Mat AB) :=
  let K := coordinates (basisPair Q) M
  quadratic (Testing.erase Prod.fst K) (K - Testing.erase Prod.fst K)

def retained (X Z : Frame A) (Y : Frame B) (M : Mat AB) :=
  ∑ j, weights Y M j * ((scores X Y M j ^ 2 + other X Z Y M j ^ 2) *
    Hidden.f (scores Z Y M j ^ 2))

theorem cross_nonnegative (Q : Setting) {M : Mat AB} (hs : State M) :
    0 ≤ crossedLoss Q M := sub_nonneg.mpr (Fair.crossed_bound hs Q.first Q.second)

theorem erased_total (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) :
    vonNeumann (Testing.erase Prod.fst (coordinates (basisPair Q) M)) =
      ∑ i, vonNeumann (condB Q.first M i) := by
  let X := coordinates (basisPair Q) M
  have h : ∀ i j, coordinates 1 (Testing.erase Prod.fst X) i j =
      if (rowsAB.symm i).1 = (rowsAB.symm j).1 then coordinates 1 X i j else 0 := by
    intro i j
    rw [coords_id,coords_id]
    rfl
  have hu := (pinch_blocks rowsAB 1 (coordinates_psd (basisPair Q) hm) h).2
  refine hu.trans (sum_congr rfl fun i _ => ?_)
  have he : slab rowsAB 1 X i = coordinates Q.second (condB Q.first M i) := by
    rw [condB_coordinates,slab,coords_id]
    rfl
  rw [show slab rowsAB 1 (coordinates (basisPair Q) M) i = _ from he,
    entropy_coordinates _ (condB_psd _ hm _)]

theorem column_sum (Q : Setting) (M : Mat AB) :
    ∑ j, bits (observed Q.first (condA Q.second M j)) =
      bits (observed Q.second (redB M)) + bits (observed Q.first (redA M)) -
      mutualBits (bornTable Q M) := by
  simp_rw [condA_table Q M]
  have hr : firstMarg (Function.swap (bornTable Q M)) = observed Q.second (redB M) :=
    Fair.col_law Q M
  have hc : secondMarg (Function.swap (bornTable Q M)) = observed Q.first (redA M) :=
    Fair.row_law Q M
  rw [← information_swap (bornTable Q M), mutualBits,information,hr,hc]
  unfold bits
  rw [← sum_div]
  ring

theorem column_loss {X : Frame A} {Q : Setting} (hp : unbiased X Q.first)
    {M : Mat AB} (hm : M.PosDef) (j : B) :
    eraseLoss id (slab colsAB 1 (coordinates (basisPair Q) M) j) =
      Real.log 2 * (bits (observed Q.first (condA Q.second M j)) -
        vonNeumann (condA Q.second M j)) -
      weights Q.second M j * ((scores X Q.second M j ^ 2 + other X Q.first Q.second M j ^ 2) *
        Hidden.f (scores Q.first Q.second M j ^ 2)) / 2 := by
  have e : slab colsAB 1 (coordinates (basisPair Q) M) j =
      coordinates Q.first (condA Q.second M j) := by
    rw [condA_coordinates,slab,coords_id]
    rfl
  have h : (condA Q.second M j).PosDef := slab_pd colsAB (basisPair ⟨1,Q.second⟩) hm j
  have s := frame_pd Q.first h
  have he := erase_spectrum s.posSemidef
  have ho : observed 1 (coordinates Q.first (condA Q.second M j)) =
      observed Q.first (condA Q.second M j) := by
    funext k
    rw [observed,coords_id]
    rfl
  rw [e,eraseLoss,column_quadratic hp h,entropy_coordinates _ h.posSemidef,
    entropy_eq (erase_pd id s).isHermitian he,ho]
  rfl

theorem phase_loss {X : Frame A} {Q : Setting} (hp : unbiased X Q.first)
    {M : Mat AB} (hm : M.PosDef) :
    phaseCost Q M - retained X Q.first Q.second M ≤
      2*Real.log 2 * crossedLoss Q M := by
  have h := reflected_blocks colsAB Prod.fst (fun _ _ => rfl) (frame_pd (basisPair Q) hm)
  simp_rw [fun j => column_loss (Q := Q) hp hm j] at h
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,column_sum,← sum_div,eraseLoss,
    erased_total Q hm.posSemidef,entropy_coordinates _ hm.posSemidef] at h
  unfold crossedLoss Fair.labelInfo Fair.ensembleInfo quantum phaseCost retained
  dsimp only
  linarith only [h]

end CQC.Cover.Physical.Bloch
