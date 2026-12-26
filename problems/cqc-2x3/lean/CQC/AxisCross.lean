import CQC.AxisQubit
import CQC.CoverConditional

/-! A direct physical argument for a fair qubit readout. The second
party may use any two projective frames. We retain the separate losses
because equality forces each of them to vanish in both orders. -/
noncomputable section
namespace CQC.Cover.Physical.Fair
open Matrix Finset CQC.Entropy
open scoped Matrix ComplexOrder Kronecker

def labelInfo (X : Frame A) (M : Mat AB) : ℝ :=
  vonNeumann (redB M) + bits (observed X (redA M)) - ∑ i, vonNeumann (condB X M i)

def ensembleInfo (Y : Frame B) (M : Mat AB) : ℝ :=
  vonNeumann (redA M) + bits (observed Y (redB M)) - ∑ j, vonNeumann (condA Y M j)

def info (U : Frame A) (Y : Frame B) (M : Mat AB) := mutualBits (bornTable ⟨U,Y⟩ M)

theorem row_law (Q : Setting) (M : Mat AB) :
    firstMarg (bornTable Q M) = observed Q.first (redA M) := funext (first_table Q M)

theorem col_law (Q : Setting) (M : Mat AB) :
    secondMarg (bornTable Q M) = observed Q.second (redB M) := funext (second_table Q M)

theorem label_bound {M : Mat AB} (hs : State M) (Q : Setting) :
    info Q.first Q.second M ≤ labelInfo Q.first M := by
  have h := (ensemble_information (condB_psd Q.first hs.1) (redB_psd hs.1)
    (condB_total Q.first M) Q.second (bornTable Q M) (condB_table Q M)).1
  rw [row_law] at h
  exact h

theorem crossed_bound {M : Mat AB} (hs : State M) (U : Frame A) (Y : Frame B) :
    labelInfo U M + ensembleInfo Y M - info U Y M ≤ quantum M := by
  let Q : Setting := ⟨U,Y⟩
  have gridLaw : grid (observed (basisPair Q) M) = bornTable Q M := rfl
  have eq := joint_bits (observed (basisPair Q) M)
  rw [gridLaw, row_law, col_law] at eq
  have h := entropy_grid Q hs.1
  unfold labelInfo ensembleInfo info quantum
  dsimp only [Q] at h eq
  linarith only [eq,h]

theorem ensemble_split {M : Mat AB} (hs : State M)
    {X Z : Frame A} (hp : unbiased X Z) (hf : ∀ i, observed X (redA M) i = 1/2)
    (Y : Frame B) :
    info X Y M + info Z Y M ≤ ensembleInfo Y M ∧
    (ensembleInfo Y M ≤ info X Y M + info Z Y M →
      coordinates Z (redA M) 0 1 = 0 ∨ (info X Y M = 0 ∧ info Z Y M = 0)) := by
  have a := centered_ensemble (condA_psd Y hs.1) (redA_psd hs.1) (condA_total Y M)
    hp hf (condA_table ⟨X,Y⟩ M) (condA_table ⟨Z,Y⟩ M)
  have e : firstMarg (Function.swap (bornTable ⟨X,Y⟩ M)) = observed Y (redB M) :=
    col_law ⟨X,Y⟩ M
  rw [e, information_swap (bornTable ⟨X,Y⟩ M), information_swap (bornTable ⟨Z,Y⟩ M)] at a
  exact a

theorem fair_readout {M : Mat AB} (hs : State M) {Q : Setting}
    (h : Boundary.mean (bornTable Q M) = 0) :
    ∀ i, observed Q.first (redA M) i = 1/2 := by
  rw [← row_law Q M]
  have a := born_total Q M
  rw [hs.2,Complex.one_re,Fin.sum_univ_two] at a
  unfold Boundary.mean at h
  rw [Finset.sum_sub_distrib] at h
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl|rfl <;>
    unfold firstMarg <;> linarith only [a,h]

theorem equality_split {M : Mat AB} (hs : State M) {Q R : Setting}
    (hp : unbiased Q.first R.first) (hf : ∀ i, observed Q.first (redA M) i = 1/2) :
    0 ≤ defect Q R M ∧ (defect Q R M = 0 →
      labelInfo R.first M = info R.first R.second M ∧
      (coordinates R.first (redA M) 0 1 = 0 ∨ M = productOfMarginals M)) := by
  have q := label_bound hs Q
  have r := label_bound hs R
  have s := crossed_bound hs R.first Q.second
  have t := crossed_bound hs Q.first R.second
  obtain ⟨aq,bq⟩ := ensemble_split hs hp hf Q.second
  obtain ⟨ar,br⟩ := ensemble_split hs hp hf R.second
  change 0 ≤ quantum M - (info Q.first Q.second M + info R.first R.second M) ∧
    (quantum M - (info Q.first Q.second M + info R.first R.second M) = 0 → _)
  constructor
  · linarith only [r,s,aq]
  intro h
  refine ⟨le_antisymm (by linarith only [h,s,aq]) r, ?_⟩
  by_cases hz : coordinates R.first (redA M) 0 1 = 0
  · exact .inl hz
  have hq := ((bq (by linarith only [h,s,r])).resolve_left hz).1
  have hr := ((br (by linarith only [h,t,q])).resolve_left hz).2
  right
  exact (subadditivity hs).2.mp (by linarith only [h,hq,hr])

end CQC.Cover.Physical.Fair
