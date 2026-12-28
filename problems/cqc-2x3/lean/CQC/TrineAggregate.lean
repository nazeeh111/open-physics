import CQC.TrineMix
import CQC.TrineJensen
import CQC.TrineChannel
import CQC.CoverConditional

/-! Put together a mixture of equiprobable trine experiments. The
numerical inequality is derived for the actual Shannon information of
the mixed table. All inputs may be degenerate. -/
open CQC.Entropy CQC.Cover CQC.Cover.Physical Finset
open scoped Matrix ComplexOrder
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 3000000

variable {K : Type*} [Fintype K]

def mixed (w : K → ℝ) (P : K → Signal) : Boundary.Table :=
  fun i j => ∑ k, w k*(P k).table i j

def totalAvailable (w : K → ℝ) (P : K → Signal) :=
  ∑ k, w k*available (P k).m (P k).s

def totalRetained (w : K → ℝ) (P : K → Signal) :=
  ∑ k, w k*retained (P k).m (P k).s

def meanCoherence (w : K → ℝ) (P : K → Signal) := ∑ k, w k*(P k).s

def fourthMoment (w : K → ℝ) (P : K → Signal) := ∑ k, w k*(P k).s^4

variable {w : K → ℝ} (P : K → Signal)
variable (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k=1)

include hw hs in
theorem forget :
    information (mixed w P) ≤ ∑ k, w k*information (P k).table :=
  Mix.common hw hs (fun k => (P k).table) (fun k => (P k).nonneg)
    (fun _ => 1/3) (fun k => (P k).uniform)

include hw hs in
theorem aggregate :
    totalRetained w P ≤ totalAvailable w P - information (mixed w P) ∧
    totalAvailable w P/2 + fourthMoment w P/96 ≤
      totalAvailable w P - information (mixed w P) ∧
    floorAt (meanCoherence w P) ≤ totalAvailable w P - information (mixed w P) := by
  have key := forget P hw hs
  have i : ∑ k, w k*retained (P k).m (P k).s ≤
      ∑ k, w k*(available (P k).m (P k).s - information (P k).table) := by
    apply sum_le_sum
    intro k _
    rw [(P k).observed]
    exact mul_le_mul_of_nonneg_left (sharp (P k).angles (P k).radius (P k).axis) (hw k)
  have j : ∑ k, w k*(information (P k).table+(P k).s^4/96) ≤
      ∑ k, w k*(available (P k).m (P k).s/2) := by
    apply sum_le_sum
    intro k _
    rw [(P k).observed]
    exact mul_le_mul_of_nonneg_left (CQC.Trine.half (P k).angles (P k).radius (P k).axis) (hw k)
  have r : ∑ k, w k*floorAt (P k).s ≤
      ∑ k, w k*(available (P k).m (P k).s - information (P k).table) := by
    apply sum_le_sum
    intro k _
    rw [(P k).observed]
    exact mul_le_mul_of_nonneg_left (coherence (P k).angles (P k).radius (P k).axis) (hw k)
  have z := average_floor hw hs (fun k => (P k).range)
  unfold totalRetained totalAvailable meanCoherence fourthMoment
  simp only [mul_sub,sum_sub_distrib] at i r
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] at j
  exact ⟨by linarith only [i,key],by linarith only [j,key],by linarith only [r,z,key]⟩

def firstCapacity (Q : Setting) (M : Mat AB) :=
  vonNeumann (redA M)+bits (secondMarg (bornTable Q M))-
    ∑ j, vonNeumann (condA Q.second M j)

theorem first_loss (Q : Setting) {M : Mat AB} (h : State M) :
    0 ≤ firstCapacity Q M - mutualBits (bornTable Q M) := by
  have u := (ensemble_information (condA_psd Q.second h.1) (redA_psd h.1)
    (condA_total Q.second M) Q.first (Function.swap (bornTable Q M)) (condA_table Q M)).1
  rw [information_swap] at u
  exact sub_nonneg.mpr u

include hw hs in
theorem physical {M : Mat AB} {Q R : Setting}
    (ht : bornTable R M = mixed w P)
    (he : quantum M = firstCapacity Q M + totalAvailable w P/Real.log 2) :
    let loss := firstCapacity Q M-mutualBits (bornTable Q M)
    loss + totalRetained w P/Real.log 2 ≤ defect Q R M ∧
    loss + (totalAvailable w P/2+fourthMoment w P/96)/Real.log 2 ≤ defect Q R M ∧
    loss + floorAt (meanCoherence w P)/Real.log 2 ≤ defect Q R M := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have aux (v : ℝ) (h : v ≤ totalAvailable w P - information (mixed w P)) :
      firstCapacity Q M-mutualBits (bornTable Q M)+v/Real.log 2 ≤ defect Q R M := by
    have e := div_le_div_of_nonneg_right h hl
    rw [sub_div] at e
    rw [defect,ht,he,show mutualBits (mixed w P) = information (mixed w P)/Real.log 2 from rfl]
    linarith only [e]
  have p := aggregate P hw hs
  exact ⟨aux _ p.1,aux _ p.2.1,aux _ p.2.2⟩

#print axioms forget
#print axioms aggregate
#print axioms first_loss
#print axioms physical
end CQC.Trine
